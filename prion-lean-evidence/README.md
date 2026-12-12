# Lean evidence: prion-general-incidence-global-stability

These files support the statement proposed in this branch's `Statements/prion-general-incidence-global-stability.lean`.
That statement is the problem as written: GAS throughout p < 1 or δ < μ (R₀ > 1), or a periodic orbit there.

| File | What it proves | Check |
|---|---|---|
| `proof.lean` | The statement, through its periodic-orbit branch (`theorem proof : type_of% @statement`). It also proves `gas_branch_false` and `periodic_witness` (a non-constant periodic solution with `HasDerivAt` at every real t). | `tools/guard.py`: accepted, axioms propext, Classical.choice, Quot.sound |
| `RefutePR32.lean` | The statement proposed in PR #32 is false. #32's definitions are copied verbatim; only `import Mathlib`. | `lake env lean`, same axioms |
| `RefutePR78.lean` | The proposition proposed in PR #78 is false, copied verbatim. | `lake env lean`, same axioms |
| `trap_check.py`, `contraction_check.py`, `tube.json` | The same certificates in exact rational arithmetic, independent of Lean: the trapping tube, and the contraction of its return map (factor exp(−423243/500000) ≈ 0.43). | `python3 -I …`, about 1 s each |

**Witness:** λ = μ = M_p = 1, δ = 1/16384, τ = 1/8192, ω = 512, γ = 1/640, p = 0 (R₀ = 2, Q∞ = 1/514).

## Replay (Lean v4.33.1, Mathlib v4.33.1, the repository's pins)

```sh
git checkout prion-lean-evidence            # in a clone of this fork
lake exe cache get
lake build "Statements.«prion-general-incidence-global-stability»"
lake env lean prion-lean-evidence/proof.lean          # about 30 s after Mathlib loads
lake env lean prion-lean-evidence/RefutePR32.lean
lake env lean prion-lean-evidence/RefutePR78.lean
cp prion-lean-evidence/proof.lean proofs/prion-general-incidence-global-stability.lean
python3 -I tools/guard.py proofs/prion-general-incidence-global-stability.lean
python3 -I prion-lean-evidence/trap_check.py
python3 -I prion-lean-evidence/contraction_check.py
```

## How the proof goes

1. **The tube.** It is built from 27 polynomial charts Z(s,u) = C(s) + u₁B₁(s) + u₂B₂(s), |s| ≤ 1, |u_j| ≤ r_j, with
   r = (2⁻¹³, 2⁻¹⁵), in the coordinates x = log(2P), H = (τV − 1)/a + a eˣ, y = log(2Q), with a = 1/128. In scaled time,
   the lifted velocity has a positive phase component and points strictly inward on every face. Consecutive charts
   meet at exact seams, and Q ≤ e⁻⁸/2 inside.
2. **The contraction.** At equal phase, the transverse part of the phase-normalized field contracts at a positive rate
   in the weighted max-norm max_j |u_j|/r_j, on every chart. So the return map around all 27 charts is a contraction
   of the entrance rectangle.
3. **The orbit.** Banach's fixed-point theorem (`ContractingWith.fixedPoint`) gives a closed orbit. It is realized on
   one solution of the field, extended periodically to all real times, and mapped back to (V, W, Q).
4. **The checks.** All chart inequalities are finitely many exact comparisons, checked by `decide +kernel`.

**Made with** OpenAI Codex (GPT-6.3 Astra) for the certificates and Lean proofs, and Claude Code (Claude Opus 5.5) for
the statement, orchestration and checking.
