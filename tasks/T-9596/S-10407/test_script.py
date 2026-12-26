import json
import subprocess

def test_run():
    res = subprocess.run(["python3", "run_full_experiment.py"], capture_output=True, text=True, timeout=180)
    assert res.returncode == 0, f"Script failed: {res.stderr}"
    data = json.loads(res.stdout)
    assert len(data) == 4, "Expected 4 curves in results"
    for item in data:
        assert 0.8 <= item["F_int"]["hit_rate"] <= 0.9
        assert 0.8 <= item["F_QR"]["hit_rate"] <= 0.9
    print(json.dumps({"ok": True}))

if __name__ == "__main__":
    test_run()
