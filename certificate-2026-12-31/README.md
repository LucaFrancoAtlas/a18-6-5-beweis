# LLAtlas · A checkable certificate for A(18,6,5) = 69

**Luca Franco · 31 December 2026 · proposed, open for review**

How many five-element subsets of an 18-element set can be chosen so that any two share at most two points? 69 are known (Aw, Chee, Ling 2003). This package proposes a computer-assisted proof that **70 are impossible**. The certificate can be checked separately from the programs that generated it.

| | |
| --- | --- |
| Hand argument | [One page](PROOF.md): two full points that share five words fix 35 words. What remains is finite |
| First check | 82 families, completeness confirmed by a double count (552,290,400 on both sides) |
| Second check | **681,509 cases, each closed by one certificate, none open** |
| Certificate | 677,707 cases use at most 34 groups of mutually exclusive words. The other 3,802 use weighted groups with total weight strictly below 35 times the minimum coverage. |

## Check it

```sh
./verify.sh            # Rust, standard library only
python3 controls.py checker/target/release/check70 classes.txt work/cert
./lean/build.sh        # optional: the formally verified check on all 681,509 cases
python3 positive_control.py classes.txt work/cert work/links codes.json   # optional, NumPy 2, slow
```

`verify.sh` must end with `PASS`. The checker rebuilds every case and every candidate list. The certificate files contain only groups and weights, so a wrong certificate file can cause a rejection but not a false proof.

## Tests against ourselves

- **Eight kinds of damaged input** are rejected, among them a missing class and a class listed twice in disguise.
- **Real codes must survive.** We followed two 68-word codes and three 69-word codes through the lists, for every suitable pair of points. Every link and every word was found and no group was used twice. In 392 of 396 pairs from the 69-word codes the certificate is used up completely.
- **Two enumerations.** Generator and checker use different search orders and agree on every list.

## What is and is not formalised

The Lean 4 theorem `closed_sound` proves that an accepted certificate excludes 35 further words. It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. The hand argument and the completeness of the enumeration are **not** formalised. The Lean program evaluates the verified check on the list of cases exported by the Rust checker. The package has not been peer reviewed. The computations were run and cross-checked with the LLAtlas verification framework (AI-assisted).

## Relation to other work

- This replaces the open point in the [earlier proposal of 16 December](https://github.com/LucaFrancoAtlas/a18-6-5-beweis/issues/1). It needs neither the 65 starts nor the third centre nor the K filter used there.
- Eli Krenzke published a full [Lean proof of A(18,6,5) ≤ 71](https://github.com/ekrenzke/constant-weight-codes) on 24 December 2026.
- On 24 December 2026 (UTC), yaosio [reported the same upper bound](https://github.com/lefttosolve2/open-math-agents/issues/357150) using an exhaustive search over 185,619 joint-link representatives after symmetry reduction. The [mathematical reductions and source code](https://github.com/yaosio/open-math-agents/tree/b83b1e6fce30894cb794e706a7ee8d675dd6fa9a/research/cs/cwcode-18-6-5), [replay script](https://github.com/yaosio/open-math-agents/blob/b83b1e6fce30894cb794e706a7ee8d675dd6fa9a/research/cs/cwcode-18-6-5/replay_exact.sh) and [completed replay log](https://github.com/yaosio/open-math-agents/blob/b83b1e6fce30894cb794e706a7ee8d675dd6fa9a/research/cs/cwcode-18-6-5/replay-clean-dec24.log) are public. The present checker keeps all labelled second links for each of the 82 first-link representatives and checks a group certificate for every pair. The reduction to two full points sharing five words, with the same 82 marked types, was published there first. We arrived at it independently and add a separately checkable certificate for every case.
- Grouping mutually exclusive candidates is the standard colouring bound for cliques. The weights come from its linear relaxation. General tools for such proofs exist, for example VeriPB. We make no priority claim.

## Files

`PROOF.md` argument · `classes.txt` the 82 families as 16-bit masks · `certificates/` one file per family · `checker/` Rust · `lean/` theorem and program · `generate/` the untrusted programs that produced the certificates · `logs/` recorded runs
