import json
import subprocess
from pathlib import Path

GUARD_PATH = Path(__file__).resolve().parent / ".lake/build/bin/agentguard"


def guard(state, action):
    request = {
        "state": state,
        "action": action
    }

    result = subprocess.run(
        [str(GUARD_PATH)],
        input=json.dumps(request) + "\n",
        capture_output=True,
        text=True,
        check=True,
        timeout=5
    )

    return json.loads(result.stdout)

if __name__ == "__main__":
    state = {
        "budget": 100,
        "spent": 0,
        "allowedTools": ["search", "read"],
        "history": []
    }

    action = {
        "tool": "search",
        "cost": 20,
        "requiredTools": []
    }

    print(guard(state, action))

    action["tool"] = "delete"
    print(guard(state, action))