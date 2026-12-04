import Lean

open Lean


structure State where
  budget : Nat
  spent : Nat
  allowedTools : List String
  history : List String
  deriving Repr, FromJson, ToJson

structure Action where
  tool : String
  cost : Nat
  requiredTools : List String
  deriving Repr, FromJson, ToJson

def isAuthorized (s : State) (a : Action) : Bool :=
  s.allowedTools.contains a.tool

def withinBudget (s : State) (a : Action) : Bool :=
  decide (s.spent + a.cost ≤ s.budget)

def meetsPreconditions (s : State) (a : Action) : Bool :=
  a.requiredTools.all (fun tool => s.history.contains tool)

def isValid (s : State) (a : Action) : Bool :=
  isAuthorized s a &&
  withinBudget s a &&
  meetsPreconditions s a

def transition (s : State) (a : Action) : State :=
  if isValid s a then
    { s with
      spent := s.spent + a.cost
      history := s.history ++ [a.tool] }
  else
    s

def initialState : State :=
  { budget := 100
    spent := 0
    allowedTools := ["search", "read"]
    history := [] }

def searchAction : Action :=
  { tool := "search"
    cost := 20
    requiredTools := [] }

def deleteAction : Action :=
  { tool := "delete"
    cost := 10
    requiredTools := [] }

#eval isValid initialState searchAction
#eval isValid initialState deleteAction

#eval transition initialState searchAction
#eval transition initialState deleteAction


def Authorization : Prop :=
  ∀ (s : State) (a : Action),
    isValid s a = true →
    isAuthorized s a = true

def executeSequence (s : State) (actions : List Action) : State :=
  match actions with
  | [] => s
  | a :: rest => executeSequence (transition s a) rest

def BudgetPreservation : Prop :=
  ∀ (s : State) (actions : List Action),
    s.spent ≤ s.budget →
    (executeSequence s actions).spent ≤ s.budget

def PreconditionValidity : Prop :=
  ∀ (s : State) (a : Action),
    isValid s a = true →
    meetsPreconditions s a = true

def StateIntegrity : Prop :=
  ∀ (s : State) (a : Action),
    isValid s a = false →
    transition s a = s

theorem authorization_proof : Authorization := by
  intro s a h
  simp [isValid] at h
  exact h.1.1

theorem precondition_proof : PreconditionValidity := by
  intro s a h
  simp [isValid] at h
  exact h.2

theorem integrity_proof : StateIntegrity := by
  intro s a h
  simp [transition, h]

theorem budget_step (s : State) (a : Action)
    (h : s.spent ≤ s.budget) :
    (transition s a).spent ≤ s.budget := by
  by_cases hv : isValid s a = true
  · have hb := hv
    simp [isValid, withinBudget] at hb
    simpa [transition, hv] using hb.1.2
  · simpa [transition, hv] using h

theorem budget_unchanged (s : State) (a : Action) :
    (transition s a).budget = s.budget := by
  by_cases h : isValid s a = true
  · simp [transition, h]
  · simp [transition, h]

theorem budget_proof : BudgetPreservation := by
  intro s actions
  induction actions generalizing s with
  | nil =>
    intro h
    simpa [executeSequence] using h
  | cons a rest ih =>
    intro h
    have hStep := budget_step s a h
    have hBudget := budget_unchanged s a
    have hNext : (transition s a).spent ≤
        (transition s a).budget := by
      rw [hBudget]
      exact hStep
    have hResult := ih (transition s a) hNext
    simpa [executeSequence, hBudget] using hResult
