import AgentGuard
import Lean

open Lean

structure GuardRequest where
  state : State
  action : Action
  deriving FromJson

structure GuardResponse where
  accepted : Bool
  state : State
  deriving ToJson

def main : IO Unit := do
  let stdin ← IO.getStdin
  let input ← stdin.getLine

  let request ← IO.ofExcept
    (Json.parse input >>= fromJson? (α := GuardRequest))

  let response : GuardResponse := {
    accepted := isValid request.state request.action
    state := transition request.state request.action
  }

  IO.println (toJson response).compress
