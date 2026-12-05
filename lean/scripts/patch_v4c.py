import io, sys
sys.stdout.reconfigure(encoding='utf-8')
p = r"C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\gen_family_v4c.py"
t = open(p, encoding="utf-8").read()

# chunk files: line comment instead of docstring + insert INST
t = t.replace(
    'f.write(HDR)\n            f.write(f"/-- {mod}: the chunk decides for {final_name}, group {gi}. -/\\n\\n")\n            f.write("namespace B5Q\\n\\nopen B5F B5J B5L Step\\n\\n")',
    'f.write(HDR)\n            f.write(f"-- {mod}: the chunk decides for {final_name}, group {gi}.\\n\\n")\n            f.write("namespace B5Q\\n\\nopen B5F B5J B5L Step\\n\\n")\n            f.write(INST)')

# chain files
t = t.replace(
    'f.write(f"\\n/-- {mod}: the forall_trans chain over the chunk groups (light:\\n"\n                "every chunk decide is supplied by the imported group files). -/\\n\\n")\n        f.write("namespace B5Q\\n\\nopen B5F B5J B5L Step\\n\\n")',
    'f.write(f"\\n-- {mod}: the forall_trans chain over the chunk groups (light:\\n"\n                "-- every chunk decide is supplied by the imported group files).\\n\\n")\n        f.write("namespace B5Q\\n\\nopen B5F B5J B5L Step\\n\\n")\n        f.write(INST)')

# umbrella
t = t.replace(
    'f.write("\\n/-- B5QFix: the umbrella - the family chain files. -/\\n\\n")\n    f.write("namespace B5Q\\n\\nopen B5F B5J B5L Step\\n\\n")',
    'f.write("\\n-- B5QFix: the umbrella - the family chain files.\\n\\n")\n    f.write("namespace B5Q\\n\\nopen B5F B5J B5L Step\\n\\n")\n    f.write(INST)')

open(p, "w", encoding="utf-8").write(t)
import subprocess
print("patched; INST occurrences:", t.count("f.write(INST)"))
