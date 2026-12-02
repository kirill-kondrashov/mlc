import json, math
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
# R36
r = json.load(open("r36_results.json"))
fig, ax = plt.subplots(1, 2, figsize=(8, 3.2))
ex = r["exhaustive"]; ch = r["chain"]
ax[0].plot([e["p"] for e in ex], [e["max_DloglamOverLogp"] for e in ex], "o-", label="max over all real centers")
ax[0].plot([c["p"] for c in ch], [c["DloglamOverLogp"] for c in ch], "s--", label="chain family L R^(p-2) C")
ax[0].set_xscale("log"); ax[0].set_yscale("log"); ax[0].set_xlabel("period p"); ax[0].set_ylabel("D log(lambda) / log p"); ax[0].legend(fontsize=7)
ax[1].plot([c["p"] for c in ch], [math.log2(c["right_eigvec_distortion"]) for c in ch], "s-", label="log2 eigvec distortion")
ax[1].plot([c["p"] for c in ch], [c["p"] - 2 for c in ch], "k:", label="p-2")
ax[1].set_xlabel("p"); ax[1].legend(fontsize=7)
fig.suptitle("R36: real Hubbard matrices, D = p-2, lambda -> 2", fontsize=9); fig.tight_layout(); fig.savefig("r36_diameter_entropy.png", dpi=90)
# R82 tips and centers
tw = json.load(open("r82_towers.json")); tp = json.load(open("tips.json"))
fig, ax = plt.subplots(1, 2, figsize=(8, 3.2))
for src, mk, lab in ((tw, "o", "next-level centers"), (None, "x", "copy tips")):
    if src is not None:
        pts = [(L["k"], L["T"], L["Q"], L["q"]) for t in src for L in t["levels"]]
    else:
        pts = [(t["k"], t["T"], t["Q"], t["steps"][-1][1]) for t in tp if "T" in t]
    k, T, Q, q = map(np.array, zip(*pts))
    ax[0].scatter(k, T, c=np.log(q), marker=mk, s=14, label=lab, cmap="viridis")
    ax[1].scatter(k, Q, c=np.log(q), marker=mk, s=14, label=lab, cmap="viridis")
kk = np.array([1, 1000.])
ax[0].axhline(math.log(2) / math.pi, color="r", ls=":", label="level-1 PLY: log2/pi")
ax[0].set_xscale("log"); ax[0].set_xlabel("k_i (period of dividing cycle)"); ax[0].set_ylabel("T_i = q_i |alpha_i - p_i/q_i|"); ax[0].legend(fontsize=7)
ax[1].plot(kk, math.pi / (kk * math.log(2)), "r:", label="PLY for period k: pi/(k log 2)")
ax[1].set_xscale("log"); ax[1].set_yscale("log"); ax[1].set_xlabel("k_i"); ax[1].set_ylabel("Q_i = q_i(-Im a)/|q_i a - p_i|^2")
ax[1].legend(fontsize=7)
fig.suptitle("R82: dividing-cycle complex rotations vs depth, colour = log q_i", fontsize=9); fig.tight_layout(); fig.savefig("r82_rotation_vs_k.png", dpi=90)
# validation + R154
v = json.load(open("validation_sizes.json"))
fig, ax = plt.subplots(1, 2, figsize=(8, 3.2))
for fam, sel in (("1/q", lambda pq: pq[0] == 1), ("Fibonacci p/q", lambda pq: pq[0] > 1 or pq[1] <= 3)):
    b = [x for x in v["bulbs"] if sel(x["pq"])]
    ax[0].plot([x["pq"][1] for x in b], [x["diam_q2_over_sin"] for x in b], "o-", label="bulb diam*q^2/sin, " + fam)
    c = [x for x in v["copies"] if sel(x["pq"]) and "root_tip" in x]
    ax[0].plot([x["pq"][1] for x in c], [x["root_tip_q2_over_sin"] for x in c], "s--", label="copy root-tip*q^2/sin, " + fam)
ax[0].set_xscale("log"); ax[0].set_xlabel("q"); ax[0].legend(fontsize=6)
for s1 in ([1, 2], [1, 5], [1, 21]):
    pts = sorted((t["steps"][1][1], t["gap_root1"] / (math.sin(math.pi * s1[0] / s1[1]) / s1[1] ** 2)) for t in tw
                 if len(t["steps"]) == 2 and t["steps"][0] == s1 and t["steps"][1][0] == 1)
    ax[1].plot(*zip(*pts), "o-", label=f"first step {s1[0]}/{s1[1]}")
qq = np.array([2, 55]); ax[1].plot(qq, 6.2 / qq, "k:", label="6.2/P0")
ax[1].set_xscale("log"); ax[1].set_yscale("log"); ax[1].set_xlabel("next relative period q_2"); ax[1].set_ylabel("|c_s - root| / (sin(pi p/q)/q^2)"); ax[1].legend(fontsize=7)
fig.suptitle("validation (left) and R154 cusp gap of model centers (right)", fontsize=9); fig.tight_layout(); fig.savefig("validation_and_r154.png", dpi=90)
