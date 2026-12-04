import Lean

open Lean

-- 1. STATE AND ACTION STRUCTURES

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


-- 2. SAFETY PREDICATES

def authorized (s : State) (a : Action) : Prop :=
  a.tool ∈ s.allowedTools

def withinBudget (s : State) (a : Action) : Prop :=
  s.spent + a.cost ≤ s.budget

def preconditionsMet (s : State) (a : Action) : Prop :=
  ∀ t ∈ a.requiredTools, t ∈ s.history


-- 3. COMBINED SAFETY GUARD

def safetyGuard (s : State) (a : Action) : Prop :=
  authorized s a ∧
  withinBudget s a ∧
  preconditionsMet s a


-- 4. DECIDABILITY

instance (s : State) (a : Action) :
    Decidable (safetyGuard s a) := by
  unfold safetyGuard authorized withinBudget preconditionsMet
  infer_instance


-- 5. CONVERT PROPOSITION TO BOOLEAN

def isSafe (s : State) (a : Action) : Bool :=
  decide (safetyGuard s a)


-- 6. STATE TRANSITION FUNCTION

def transition (s : State) (a : Action) : State :=
  if safetyGuard s a then
    { s with
      spent := s.spent + a.cost
      history := s.history ++ [a.tool] }
  else
    s


-- 7. AUTHORIZATION PROOF

theorem authorization_safe
    (s : State) (a : Action)
    (h : safetyGuard s a) :
    authorized s a := by
  exact h.1


-- 8. PRECONDITION PROOF

theorem preconditions_safe
    (s : State) (a : Action)
    (h : safetyGuard s a) :
    preconditionsMet s a := by
  exact h.2.2


-- 9. BUDGET PRESERVATION PROOF

theorem budget_safe
    (s : State) (a : Action)
    (h : s.spent ≤ s.budget) :
    (transition s a).spent ≤
    (transition s a).budget := by

  by_cases hg : safetyGuard s a
  · have hb := hg.2.1
    simpa [transition, hg, withinBudget] using hb
  · simpa [transition, hg] using h


-- 10. STATE INTEGRITY PROOF

theorem state_integrity
    (s : State) (a : Action)
    (h : ¬ safetyGuard s a) :
    transition s a = s := by
  simp [transition, h]
