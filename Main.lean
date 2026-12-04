import AgentGuard

open Lean

-- JSON input from Python

structure Request where
  state : State
  action : Action
  deriving FromJson


-- JSON output to Python

structure Response where
  accepted : Bool
  state : State
  deriving ToJson


def main : IO Unit := do

  -- Read input from Python
  let stdin ← IO.getStdin
  let line ← stdin.getLine

  -- Parse JSON into a Request
  match Json.parse line >>=
    (fun j => fromJson? (α := Request) j) with

  | .error msg =>
    throw (IO.userError msg)

  | .ok req =>
    let response : Response := {
      accepted := isSafe req.state req.action
      state := transition req.state req.action
    }

    -- Return JSON to Python
    IO.println (toJson response).compress
