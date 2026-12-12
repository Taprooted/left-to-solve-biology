/-
Evidence for the statement in Statements/prion-general-incidence-global-stability.lean (the literal
disjunction): its GAS branch is false. Witness λ = μ = M_p = 1, δ = 1/16384, τ = 1/8192, ω = 512,
γ = 1/640, p = 0 (R₀ = 2): a forward solution in the open octant stays in a compact tube (27 polynomial
charts, checked by `decide +kernel`) where Q ≤ exp(-8)/2 < Q∞ = 1/514. Hence the statement is equivalent
to its periodic-orbit branch (`statement_iff_periodic_branch`).
-/
import Mathlib
import Statements.«prion-general-incidence-global-stability»

open Filter Topology

namespace Bio.prion_general_incidence_global_stability

-- (statement definitions come from the imported statement module)

abbrev State := ℝ × ℝ × ℝ

/-- z solves z' = G z on I (derivatives within I). -/
def Solves (G : State → State) (z : ℝ → State) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt z (G (z t)) I t

noncomputable def a : ℝ := 1 / 128
noncomputable def d : ℝ := a ^ 2
noncomputable def T : ℝ := 2 * a ^ 2
noncomputable def g : ℝ := 1 / 640

/-- The field in coordinates (x, H, y) and time σ = a t. -/
noncomputable def F₀ (u : State) : State :=
  let e := Real.exp u.1
  let k := 32768 * Real.exp u.2.2
  let w := Real.exp (g * (u.1 - u.2.2))
  ((u.2.1 - a * e - k) / (1 + a * k), 1 - a * u.2.1 - (1 - d) * e, (w - 1) / a)

/-- Recover (V, W, Q) from (x, H, y). -/
noncomputable def Ψ (u : State) : State :=
  ((1 + a * u.2.1 - a ^ 2 * Real.exp u.1) / T,
    Real.exp (g * (u.1 - u.2.2)), Real.exp u.2.2 / 2)

theorem a_pos : 0 < a := by norm_num [a]

theorem R0_witness : R0 1 (1/8192) (1/16384) 1 = 2 := by
  norm_num [R0]

theorem admissible_witness : Admissible 1 (1/8192) (1/16384) 1 512 1 (1/640) 0 := by
  norm_num [Admissible, R0_witness]

theorem endemic_witness :
    endemic 1 (1/8192) (1/16384) 1 512 1 = (513 / (514 * d), 1, 1 / 514) := by
  norm_num [endemic, R0_witness, d, a]

theorem F0_smooth : ContDiff ℝ 1 F₀ := by
  unfold F₀
  dsimp only
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · apply ContDiff.fun_div
    · fun_prop
    · fun_prop
    · intro u
      have ha := a_pos
      positivity
  · fun_prop
  · fun_prop

/-- The differential of the inverse coordinate map in an arbitrary direction. -/
theorem fderiv_Ψ_apply (u v : State) :
    fderiv ℝ Ψ u v =
      ((a * v.2.1 - a ^ 2 * (Real.exp u.1 * v.1)) / T,
       Real.exp (g * (u.1 - u.2.2)) * (g * (v.1 - v.2.2)),
       Real.exp u.2.2 * v.2.2 / 2) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) u
  have hV := (((h.snd.fst.const_mul a).const_add 1).sub
    (h.fst.exp.const_mul (a ^ 2))).mul_const T⁻¹
  have hW := ((h.fst.sub h.snd.snd).const_mul g).exp
  have hQ := h.snd.snd.exp.mul_const (2 : ℝ)⁻¹
  have hΨ := (hV.prodMk (hW.prodMk hQ)).fderiv
  unfold Ψ
  simp only [div_eq_mul_inv]
  refine (congrArg (fun L : State →L[ℝ] State => L v) hΨ).trans ?_
  exact Prod.ext (mul_comm T⁻¹ _) (Prod.ext rfl (mul_comm (2 : ℝ)⁻¹ _))

/-- The incidence times V is 1 plus the original-time rate of change of x. -/
private theorem incidence_mul_V (u : State) :
    incidence (1/8192) 512 1 (Ψ u).2.2 * (Ψ u).1 = 1 + a * (F₀ u).1 := by
  have hk : 512 * (Real.exp u.2.2 / 2) = a * (32768 * Real.exp u.2.2) := by
    unfold a
    ring
  have hτ : (1 : ℝ) / 8192 = T := by norm_num [T, a]
  have ha := a_pos
  have hT : 0 < T := by unfold T; positivity
  simp only [incidence, Ψ, F₀, mul_one, hk, hτ]
  field_simp
  ring

theorem Ψ_rpow (u : State) :
    (Ψ u).2.1 ^ (1 / (1 / 640 : ℝ)) = Real.exp (u.1 - u.2.2) := by
  rw [Ψ, ← Real.exp_mul]
  congr 1
  unfold g
  ring

private theorem field_on_Ψ (u : State) :
    field 1 (1/8192) (1/16384) 1 512 1 (1/640) 0 (Ψ u) =
      (1 - (1/16384) * (Ψ u).1 - (1 + a * (F₀ u).1) * (Real.exp u.1 / 2),
       g * (Ψ u).2.1 * (1 + a * (F₀ u).1 - (Ψ u).2.1),
       (Ψ u).2.2 * ((Ψ u).2.1 - 1)) := by
  have hP : (Ψ u).2.1 ^ (1 / (1 / 640 : ℝ)) * (Ψ u).2.2 = Real.exp u.1 / 2 := by
    rw [Ψ_rpow]
    change Real.exp (u.1 - u.2.2) * (Real.exp u.2.2 / 2) = _
    rw [← mul_div_assoc, ← Real.exp_add, sub_add_cancel]
  simp only [field, mul_zero, Real.rpow_zero, one_mul]
  rw [← incidence_mul_V u, ← hP]
  refine Prod.ext ?_ rfl
  dsimp only
  ring

/-- The factor a converts the differential in scaled time to the original field. -/
theorem transfer_identity (u : State) :
    a • fderiv ℝ Ψ u (F₀ u) = field 1 (1/8192) (1/16384) 1 512 1 (1/640) 0 (Ψ u) := by
  have hH : (F₀ u).2.1 = 1 - a * u.2.1 - (1 - d) * Real.exp u.1 := rfl
  have hy : (F₀ u).2.2 = ((Ψ u).2.1 - 1) / a := rfl
  rw [fderiv_Ψ_apply, field_on_Ψ, hH, hy]
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, Ψ, T, d, a]
  exact ⟨by ring, by ring, by ring⟩

/-- Both compositions use derivatives within the closed half-line, including at zero. -/
theorem transfer {z : ℝ → State} (hz : Solves F₀ z (Set.Ici 0))
    (hpos : ∀ σ, 0 ≤ σ → 0 < 1 + a * (z σ).2.1 - a ^ 2 * Real.exp (z σ).1) :
    IsForwardSolution 1 (1/8192) (1/16384) 1 512 1 (1/640) 0 (fun t => Ψ (z (a * t))) := by
  have hm : Set.MapsTo (fun t => a * t) (Set.Ici (0 : ℝ)) (Set.Ici 0) :=
    fun _ ht => mul_nonneg a_pos.le ht
  have hΨ : Differentiable ℝ Ψ := by unfold Ψ; fun_prop
  intro t ht
  have hσ : 0 ≤ a * t := hm ht
  constructor
  · have hT : 0 < T := by norm_num [T, a]
    exact ⟨div_pos (hpos _ hσ) hT, Real.exp_pos _, div_pos (Real.exp_pos _) (by norm_num)⟩
  · have hcurve := (hΨ (z (a * t))).hasFDerivAt.comp_hasDerivWithinAt (a * t) (hz _ hσ)
    have htime : HasDerivWithinAt (fun s => a * s) a (Set.Ici 0) t :=
      (hasDerivAt_const_mul a).hasDerivWithinAt
    have hcomp := hcurve.scomp t htime hm
    rw [transfer_identity] at hcomp
    exact hcomp

/-- The quadratic bound at 2 gives exp 8 ≥ 5⁴ > 257. -/
theorem low_Q_lt_endemic : Real.exp (-8) / 2 < 1 / 514 := by
  have h : 5 ≤ Real.exp 2 := by
    have he := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num)
    norm_num at he
    exact he
  have h8 : 257 < Real.exp 8 := calc
    (257 : ℝ) < 5 ^ 4 := by norm_num
    _ ≤ Real.exp 2 ^ 4 := by gcongr
    _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, ← one_div, div_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

theorem not_tendsto_of_low_Q {x : ℝ → State}
    (_hx : IsForwardSolution 1 (1/8192) (1/16384) 1 512 1 (1/640) 0 x)
    (hQ : ∀ t, 0 ≤ t → (x t).2.2 ≤ Real.exp (-8) / 2) :
    ¬ Tendsto x atTop (𝓝 (endemic 1 (1/8192) (1/16384) 1 512 1)) := by
  intro hlim
  rw [endemic_witness] at hlim
  have hlimQ : Tendsto (fun t => (x t).2.2) atTop (𝓝 (1 / 514)) :=
    hlim.snd_nhds.snd_nhds
  exact low_Q_lt_endemic.not_ge (le_of_tendsto hlimQ ((eventually_ge_atTop 0).mono hQ))

theorem statement_of_trapped_solution
    (h : ∃ z : ℝ → State, Solves F₀ z (Set.Ici 0) ∧
      ∀ σ, 0 ≤ σ → 0 < 1 + a * (z σ).2.1 - a ^ 2 * Real.exp (z σ).1 ∧ (z σ).2.2 ≤ -8) :
    ∃ lam τ δ μ ω Mp γ p : ℝ, Admissible lam τ δ μ ω Mp γ p ∧
      ¬ GloballyAsymptoticallyStable lam τ δ μ ω Mp γ p := by
  obtain ⟨z, hz, htrap⟩ := h
  refine ⟨1, 1/8192, 1/16384, 1, 512, 1, 1/640, 0, admissible_witness, ?_⟩
  intro hgas
  have hx := transfer hz (fun σ hσ => (htrap σ hσ).1)
  refine not_tendsto_of_low_Q hx ?_ (hgas.2 _ hx)
  intro t ht
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (htrap (a * t) (mul_nonneg a_pos.le ht)).2) (by norm_num)

end Bio.prion_general_incidence_global_stability

open Set Filter Topology
namespace Bio.prion_general_incidence_global_stability
def Viable (G : State → State) (S : Set State) : Prop :=
  ∀ x ∈ S, ∃ d : ℝ, 0 < d ∧ ∃ z : ℝ → State,
    z 0 = x ∧ Solves G z (Icc 0 d) ∧ MapsTo z (Icc 0 d) S

def Invariant (G : State → State) (S : Set State) : Prop :=
  ∀ (T : ℝ) (z : ℝ → State), 0 ≤ T → Solves G z (Icc 0 T) →
    z 0 ∈ S → MapsTo z (Icc 0 T) S

lemma solves_cont {G : State → State} {z : ℝ → State} {I : Set ℝ}
    (h : Solves G z I) : ContinuousOn z I :=
  fun t ht => (h t ht).continuousWithinAt

lemma solves_sub {G : State → State} {z : ℝ → State} {I J : Set ℝ}
    (h : Solves G z I) (hs : J ⊆ I) : Solves G z J :=
  fun t ht => (h t (hs ht)).mono hs

lemma solves_shift {G : State → State} {z : ℝ → State} {b c : ℝ}
    (h : Solves G z (Icc b c)) (s : ℝ) :
    Solves G (fun t => z (t + s)) (Icc (b - s) (c - s)) := by
  have hm : MapsTo (fun t : ℝ => t + s) (Icc (b - s) (c - s)) (Icc b c) :=
    fun _ ht => ⟨sub_le_iff_le_add.mp ht.1, le_sub_iff_add_le.mp ht.2⟩
  intro t ht
  have hd : HasDerivWithinAt (fun u : ℝ => u + s) 1 (Icc (b - s) (c - s)) t :=
    ((hasDerivAt_id' t).add_const s).hasDerivWithinAt
  simpa only [one_smul, Function.comp_def] using (h _ (hm ht)).scomp t hd hm

/-- Picard–Lindelöf gives the same positive time for all initial data near x. -/
private lemma ivp_near (G : State → State) (x : State) (h : ContDiffAt ℝ 1 G x) :
    ∃ U ∈ 𝓝 x, ∃ d : ℝ, 0 < d ∧ ∀ y ∈ U, ∃ z : ℝ → State,
      z 0 = y ∧ Solves G z (Icc 0 d) := by
  obtain ⟨r, hr, d, hd, flow⟩ :=
    h.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  refine ⟨Metric.closedBall x r, Metric.closedBall_mem_nhds x hr, d / 2, half_pos hd, ?_⟩
  intro y hy
  obtain ⟨z, hz, hz'⟩ := flow y hy
  refine ⟨z, hz, fun t ht => (hz' t ⟨?_, ?_⟩).hasDerivWithinAt⟩
  · exact (sub_lt_self 0 hd).trans_le ht.1
  · rw [zero_add]
    exact ht.2.trans_lt (half_lt_self hd)

lemma ivp_local (G : State → State) (x : State) (h : ContDiffAt ℝ 1 G x) :
    ∃ d : ℝ, 0 < d ∧ ∃ z : ℝ → State, z 0 = x ∧ Solves G z (Icc 0 d) := by
  obtain ⟨U, hU, d, hd, flow⟩ := ivp_near G x h
  exact ⟨d, hd, flow x (mem_of_mem_nhds hU)⟩

/-- A finite cover suffices, since times on two sets can be replaced by their minimum. -/
lemma uniform_local (G : State → State) (h : ContDiff ℝ 1 G)
    {S : Set State} (hc : IsCompact S) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ S, ∃ z : ℝ → State,
      z 0 = x ∧ Solves G z (Icc 0 d) := by
  refine hc.induction_on (p := fun U => ∃ d : ℝ, 0 < d ∧ ∀ x ∈ U, ∃ z : ℝ → State,
    z 0 = x ∧ Solves G z (Icc 0 d)) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun x hx => (notMem_empty x hx).elim⟩
  · rintro A B hAB ⟨d, hd, flow⟩
    exact ⟨d, hd, fun x hx => flow x (hAB hx)⟩
  · rintro A B ⟨d, hd, f⟩ ⟨e, he, g⟩
    refine ⟨min d e, lt_min hd he, ?_⟩
    rintro x (hx | hx)
    · obtain ⟨z, hz, hs⟩ := f x hx
      exact ⟨z, hz, solves_sub hs (Icc_subset_Icc_right (min_le_left d e))⟩
    · obtain ⟨z, hz, hs⟩ := g x hx
      exact ⟨z, hz, solves_sub hs (Icc_subset_Icc_right (min_le_right d e))⟩
  · intro x _
    obtain ⟨U, hU, flow⟩ := ivp_near G x h.contDiffAt
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, flow⟩

/-- Only the union of the two compact path images needs a Lipschitz bound. -/
lemma ivp_unique {G : State → State} {x y : ℝ → State} {b c : ℝ}
    (h : ∀ z, ContDiffAt ℝ 1 G z) (_hbc : b ≤ c)
    (hx : Solves G x (Icc b c)) (hy : Solves G y (Icc b c))
    (h0 : x b = y b) : EqOn x y (Icc b c) := by
  let K := x '' Icc b c ∪ y '' Icc b c
  have hc : IsCompact K := (isCompact_Icc.image_of_continuousOn (solves_cont hx)).union
    (isCompact_Icc.image_of_continuousOn (solves_cont hy))
  have hl : LocallyLipschitz G := fun z => (h z).exists_lipschitzOnWith
  obtain ⟨L, hL⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hl.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => G) (s := fun _ => K)
    (fun _ _ => hL) (solves_cont hx)
    (fun t ht => (hx t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inl (mem_image_of_mem x (Ico_subset_Icc_self ht)))
    (solves_cont hy)
    (fun t ht => (hy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inr (mem_image_of_mem y (Ico_subset_Icc_self ht))) h0

/-- A positive right derivative forces strict increase from the initial value. -/
lemma enters_right {z : ℝ → ℝ} {D v : ℝ} (hd : 0 < D)
    (hz : HasDerivWithinAt z v (Icc 0 D) 0) (hv : 0 < v) :
    ∃ e ∈ Ioc 0 D, ∀ t ∈ Ioc 0 e, z 0 < z t := by
  have hr : HasDerivWithinAt z v (Ioi 0) 0 :=
    hz.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hd)
  have lim : Tendsto (slope z 0) (𝓝[>] 0) (𝓝 v) :=
    (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 by simp)).mp hr
  have pos : {t : ℝ | 0 < slope z 0 t} ∈ 𝓝[>] (0 : ℝ) := lim (Ioi_mem_nhds hv)
  obtain ⟨e, he, he'⟩ :=
    mem_nhdsGT_iff_exists_Ioc_subset.mp (inter_mem (Ioc_mem_nhdsGT hd) pos)
  refine ⟨e, (he' (right_mem_Ioc.mpr he)).1, fun t ht => ?_⟩
  exact (slope_pos_iff_of_le ht.1.le).mp (he' ht).2

lemma closed_right {S : Set ℝ} {T : ℝ} (_hT : 0 ≤ T)
    (hc : IsClosed S) (hz : (0 : ℝ) ∈ S)
    (hr : ∀ t ∈ S ∩ Ico 0 T, ∃ b ∈ Ioc t T, Icc t b ⊆ S) :
    Icc 0 T ⊆ S := by
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hc.inter isClosed_Icc) hz ?_
  intro t ht
  obtain ⟨b, hb, hsub⟩ := hr t ht
  exact mem_of_superset (Icc_mem_nhdsGT hb.1) hsub

/-- At each time in the closed set, uniqueness identifies the shifted trajectory
with a viable solution for a short interval. -/
lemma barrier {G : State → State} {S : Set State}
    (h : ∀ z, ContDiffAt ℝ 1 G z) (hc : IsClosed S)
    (hv : Viable G S) : Invariant G S := by
  intro T z hT hz hz0
  have hclosed : IsClosed (Icc 0 T ∩ z ⁻¹' S) :=
    (solves_cont hz).preimage_isClosed_of_isClosed isClosed_Icc hc
  suffices Icc 0 T ⊆ Icc 0 T ∩ z ⁻¹' S from fun _ ht => (this ht).2
  refine closed_right hT hclosed ⟨⟨le_rfl, hT⟩, hz0⟩ ?_
  rintro a ⟨⟨_, ha⟩, ha0, haT⟩
  obtain ⟨d, hd, w, hw0, hw, hws⟩ := hv (z a) ha
  let e := min (T - a) d
  have he : 0 < e := lt_min (sub_pos.mpr haT) hd
  have heT : e + a ≤ T := le_sub_iff_add_le.mp (min_le_left _ _)
  have hew : Icc 0 e ⊆ Icc 0 d := Icc_subset_Icc_right (min_le_right _ _)
  have hshift : Solves G (fun u => z (u + a)) (Icc 0 e) :=
    solves_sub (solves_shift hz a)
      (Icc_subset_Icc (sub_le_self 0 ha0) (min_le_left _ _))
  have heq := ivp_unique h he.le hshift (solves_sub hw hew)
    (by simpa only [zero_add] using hw0.symm)
  refine ⟨e + a, ⟨lt_add_of_pos_left a he, heT⟩, ?_⟩
  intro u hu
  refine ⟨⟨ha0.trans hu.1, hu.2.trans heT⟩, ?_⟩
  have hu' : u - a ∈ Icc 0 e := ⟨sub_nonneg.mpr hu.1, sub_le_iff_le_add.mpr hu.2⟩
  have hequ : z u = w (u - a) := by simpa only [sub_add_cancel] using heq hu'
  change z u ∈ S
  rw [hequ]
  exact hws (hew hu')

/-- On a closed time domain, the within-derivative condition extends vacuously
to points outside the domain. This lets us take unions even at a shared endpoint. -/
private lemma deriv_on_closed {G : State → State} {x y : ℝ → State} {I : Set ℝ}
    (hc : IsClosed I) (h : Solves G x I) (he : EqOn y x I) (t : ℝ) :
    HasDerivWithinAt y (G (y t)) I t := by
  by_cases ht : t ∈ I
  · rw [he ht]
    exact (h t ht).congr_of_mem (fun _ hu => he hu) ht
  · apply hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
    exact HasFDerivWithinAt.of_notMem_closure (by rwa [hc.closure_eq])

lemma paste {G : State → State} {x y : ℝ → State} {b c : ℝ}
    (hb : 0 < b) (hbc : b < c) (hx : Solves G x (Icc 0 b))
    (hy : Solves G y (Icc b c)) (hj : x b = y b) :
    Solves G (fun t => if t ≤ b then x t else y t) (Icc 0 c) := by
  let z := fun t => if t ≤ b then x t else y t
  have hl : EqOn z x (Icc 0 b) := fun _ ht => if_pos ht.2
  have hr : EqOn z y (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · exact (if_pos le_rfl).trans hj
    · exact if_neg h.not_ge
  intro t _
  rw [← Icc_union_Icc_eq_Icc hb.le hbc.le]
  exact (deriv_on_closed isClosed_Icc hx hl t).union (deriv_on_closed isClosed_Icc hy hr t)

/-- Invariance allows a restart at every multiple of the uniform existence time. -/
lemma arbitrarily_long {G : State → State} {S : Set State}
    (h : ContDiff ℝ 1 G) (hc : IsCompact S) (hi : Invariant G S)
    {x : State} (hx : x ∈ S) (T : ℝ) :
    ∃ b : ℝ, T < b ∧ 0 < b ∧ ∃ z : ℝ → State, z 0 = x ∧ Solves G z (Icc 0 b) := by
  obtain ⟨d, hd, flow⟩ := uniform_local G h hc
  have steps (n : ℕ) : ∃ z : ℝ → State, z 0 = x ∧ Solves G z (Icc 0 (n * d + d)) := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul, zero_add] using flow x hx
    | succ n ih =>
      obtain ⟨z, hz, hs⟩ := ih
      let b := (n : ℝ) * d + d
      have hb : 0 < b := add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) hd.le) hd
      have hbS : z b ∈ S :=
        hi b z hb.le hs (by rwa [hz]) (right_mem_Icc.mpr hb.le)
      obtain ⟨w, hw, hw'⟩ := flow (z b) hbS
      have hshift : Solves G (fun t => w (t + -b)) (Icc b (b + d)) := by
        simpa only [sub_neg_eq_add, zero_add, add_comm d b] using solves_shift hw' (-b)
      have hj : z b = w (b + -b) := by rw [add_neg_cancel, hw]
      rw [Nat.cast_succ, add_mul, one_mul]
      refine ⟨_, ?_, paste hb (lt_add_of_pos_right b hd) hs hshift hj⟩
      exact (if_pos hb.le).trans hz
  obtain ⟨n, hn⟩ := exists_nat_gt (T / d)
  exact ⟨n * d + d, ((div_lt_iff₀ hd).mp hn).trans (lt_add_of_pos_right _ hd),
    by positivity, steps n⟩

/-- A compact viable set supports a forward solution from each of its points. -/
theorem global_trap {G : State → State} {S : Set State}
    (h : ContDiff ℝ 1 G) (hc : IsCompact S) (hv : Viable G S)
    {x : State} (hx : x ∈ S) :
    ∃ z : ℝ → State, z 0 = x ∧ Solves G z (Set.Ici 0) ∧ Set.MapsTo z (Set.Ici 0) S := by
  have smooth : ∀ y, ContDiffAt ℝ 1 G y := fun _ => h.contDiffAt
  have hi := barrier smooth hc.isClosed hv
  choose b hb hb0 z hz0 hz using arbitrarily_long h hc hi hx
  -- The segment chosen at t extends strictly beyond t. At any u in that
  -- segment, compare the two choices on [0,u], including the endpoint u.
  let w := fun t => z t t
  have agree (t : ℝ) : EqOn w (z t) (Icc 0 (b t)) := by
    intro u hu
    have hu₁ := solves_sub (hz u) (Icc_subset_Icc_right (hb u).le)
    have hu₂ := solves_sub (hz t) (Icc_subset_Icc_right hu.2)
    exact ivp_unique smooth hu.1 hu₁ hu₂ ((hz0 u).trans (hz0 t).symm)
      (right_mem_Icc.mpr hu.1)
  refine ⟨w, hz0 0, ?_, ?_⟩
  · intro t _
    -- This is a relative neighborhood even at the initial time.
    have hneigh : Icc 0 (b t) ∈ 𝓝[Ici 0] t :=
      inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds (hb t))
    exact (deriv_on_closed isClosed_Icc (hz t) (agree t) t).mono_of_mem_nhdsWithin hneigh
  · intro t ht
    exact hi (b t) (z t) (hb0 t).le (hz t) (by rwa [hz0 t]) ⟨ht, (hb t).le⟩
/-- Closed parameter domain in the order (s, u₁, u₂). -/
def box (r₁ r₂ : ℝ) : Set State :=
  {p | |p.1| ≤ 1 ∧ |p.2.1| ≤ r₁ ∧ |p.2.2| ≤ r₂}

/-- A certificate may supply the velocity q separately at each parameter point. -/
def GoodChart (G Z : State → State) (r₁ r₂ : ℝ) : Prop :=
  ContDiff ℝ 2 Z ∧
  ∀ p ∈ box r₁ r₂, (fderiv ℝ Z p).det ≠ 0 ∧
    ∃ q : State, fderiv ℝ Z p q = G (Z p) ∧ 0 < q.1 ∧
      (p.2.1 = r₁ → q.2.1 < 0) ∧ (p.2.1 = -r₁ → 0 < q.2.1) ∧
      (p.2.2 = r₂ → q.2.2 < 0) ∧ (p.2.2 = -r₂ → 0 < q.2.2)

/-- An explicit solver for the three columns suffices to certify the determinant. -/
lemma chart_det_ne_zero_of_solve {J : State →L[ℝ] State}
    (h : ∀ b : State, ∃ v : State, J v = b) : J.det ≠ 0 := by
  intro hzero
  exact (LinearMap.range_lt_top_of_det_eq_zero (f := J.toLinearMap) hzero).ne
    (LinearMap.range_eq_top.mpr h)

theorem isCompact_box (r₁ r₂ : ℝ) : IsCompact (box r₁ r₂) := by
  have h : box r₁ r₂ = Icc (-1 : ℝ) 1 ×ˢ (Icc (-r₁) r₁ ×ˢ Icc (-r₂) r₂) := by
    ext p
    simp only [box, mem_ofPred_eq, abs_le, mem_prod, mem_Icc]
  rw [h]
  exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem isCompact_of_charts {n : ℕ} {G : State → State}
    (Z : Fin n → State → State) (r₁ r₂ : ℝ)
    (hgood : ∀ i, GoodChart G (Z i) r₁ r₂) :
    IsCompact (⋃ i, Z i '' box r₁ r₂) :=
  isCompact_iUnion fun i => (isCompact_box r₁ r₂).image (hgood i).1.continuous

/-- At an outgoing face take the incoming representative in the next chart. -/
private lemma choose_piece {n : ℕ} [NeZero n] {Z : Fin n → State → State} {r₁ r₂ : ℝ}
    (hseam : ∀ i u₁ u₂, |u₁| ≤ r₁ → |u₂| ≤ r₂ → Z i (1, u₁, u₂) = Z (i + 1) (-1, u₁, u₂))
    {x : State} (hx : x ∈ ⋃ i, Z i '' box r₁ r₂) :
    ∃ i p, p ∈ box r₁ r₂ ∧ p.1 < 1 ∧ Z i p = x := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨⟨s, u₁, u₂⟩, hp, rfl⟩ := hi
  change |s| ≤ 1 ∧ |u₁| ≤ r₁ ∧ |u₂| ≤ r₂ at hp
  rcases (abs_le.mp hp.1).2.lt_or_eq with hs | hs
  · exact ⟨i, (s, u₁, u₂), hp, hs, rfl⟩
  · subst s
    refine ⟨i + 1, (-1, u₁, u₂), ⟨?_, hp.2⟩, ?_, (hseam i u₁ u₂ hp.2.1 hp.2.2).symm⟩
    · norm_num
    · norm_num

/-- At an active lower face use the sign of the right difference quotient.
At an inactive face continuity suffices. -/
private lemma above_lower_face {f : ℝ → ℝ} {a v : ℝ} (hf : HasDerivAt f v 0)
    (ha : a ≤ f 0) (hv : f 0 = a → 0 < v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), a < f t := by
  rcases ha.eq_or_lt with he | h
  · have lim := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
    have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope f 0 t :=
      lim (Ioi_mem_nhds (hv he.symm))
    filter_upwards [self_mem_nhdsWithin, pos] with t ht ht'
    exact he.trans_lt ((slope_pos_iff_of_le (mem_Ioi.mp ht).le).mp ht')
  · exact hf.continuousAt.continuousWithinAt (s := Ioi 0) (Ioi_mem_nhds h)

private lemma between_faces {f : ℝ → ℝ} {r v : ℝ} (hf : HasDerivAt f v 0)
    (hb : |f 0| ≤ r) (hi : f 0 = r → v < 0) (lo : f 0 = -r → 0 < v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), |f t| ≤ r := by
  have lower := above_lower_face hf (abs_le.mp hb).1 lo
  have upper := above_lower_face hf.neg (neg_le_neg (abs_le.mp hb).2)
    (fun h => neg_pos.mpr (hi (neg_inj.mp h)))
  filter_upwards [lower, upper] with t hl hu
  exact abs_le.mpr ⟨hl.le, le_of_neg_le_neg hu.le⟩

/-- All six inequalities hold on a single right neighborhood, even at corners. -/
private lemma short_box {w : ℝ → State} {p q : State} {r₁ r₂ : ℝ}
    (hw : HasDerivAt w q 0) (hw0 : w 0 = p) (hp : p ∈ box r₁ r₂)
    (hs : p.1 < 1) (hq : 0 < q.1)
    (h₁ : p.2.1 = r₁ → q.2.1 < 0) (h₁' : p.2.1 = -r₁ → 0 < q.2.1)
    (h₂ : p.2.2 = r₂ → q.2.2 < 0) (h₂' : p.2.2 = -r₂ → 0 < q.2.2) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), w t ∈ box r₁ r₂ := by
  subst p
  have h := hasFDerivAt_id (𝕜 := ℝ) (w 0)
  have ds : HasDerivAt (fun t => (w t).1) q.1 0 :=
    h.fst.comp_hasDerivAt 0 hw
  have du₁ : HasDerivAt (fun t => (w t).2.1) q.2.1 0 :=
    h.snd.fst.comp_hasDerivAt 0 hw
  have du₂ : HasDerivAt (fun t => (w t).2.2) q.2.2 0 :=
    h.snd.snd.comp_hasDerivAt 0 hw
  have phase := between_faces ds hp.1 (fun h => (hs.ne h).elim) (fun _ => hq)
  exact phase.and ((between_faces du₁ hp.2.1 h₁ h₁').and (between_faces du₂ hp.2.2 h₂ h₂'))

/-- Invert the chart just around p. The equation for q identifies the
derivative of the lifted curve, without any regularity assumption on q. -/
private lemma chart_local_lift {Z : State → State} {p q : State} {z : ℝ → State}
    (hZ : ContDiff ℝ 2 Z) (hdet : (fderiv ℝ Z p).det ≠ 0)
    (hz0 : z 0 = Z p) (hz : HasDerivAt z (fderiv ℝ Z p q) 0) :
    ∃ w : ℝ → State, w 0 = p ∧ HasDerivAt w q 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), Z (w t) = z t := by
  let e := (fderiv ℝ Z p).toContinuousLinearEquivOfDetNeZero hdet
  have hD : HasStrictFDerivAt Z (e : State →L[ℝ] State) p := by
    rw [show (e : State →L[ℝ] State) = fderiv ℝ Z p from
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hdet]
    exact hZ.hasStrictFDerivAt (by norm_num)
  let Y := hD.localInverse Z e p
  refine ⟨Y ∘ z, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, hz0]
    exact hD.localInverse_apply_image
  · have hy : HasFDerivAt Y (e.symm : State →L[ℝ] State) (Z p) :=
      hD.to_localInverse.hasFDerivAt
    exact (hy.comp_hasDerivAt_of_eq 0 hz hz0.symm).congr_deriv (e.symm_apply_apply q)
  · have ht : Tendsto z (𝓝 0) (𝓝 (Z p)) := by
      rw [← hz0]
      exact hz.continuousAt
    exact ht.eventually hD.eventually_right_inverse

/-- Each point has a positive forward solution segment in the union.
The face implications alone suffice for the bounds, so radius positivity is unused. -/
theorem viable_of_charts {n : ℕ} [NeZero n] (G : State → State) (hG : ContDiff ℝ 1 G)
    (Z : Fin n → State → State) (r₁ r₂ : ℝ) (_hr : 0 < r₁ ∧ 0 < r₂)
    (hgood : ∀ i, GoodChart G (Z i) r₁ r₂)
    (hseam : ∀ i u₁ u₂, |u₁| ≤ r₁ → |u₂| ≤ r₂ → Z i (1, u₁, u₂) = Z (i + 1) (-1, u₁, u₂)) :
    Viable G (⋃ i, Z i '' box r₁ r₂) := by
  intro x hx
  obtain ⟨i, p, hp, hs, rfl⟩ := choose_piece hseam hx
  obtain ⟨hZ, hbox⟩ := hgood i
  obtain ⟨hdet, q, heq, hq, h₁, h₁', h₂, h₂'⟩ := hbox p hp
  have hg : ContDiffAt ℝ 1 G (Z i p) := hG.contDiffAt
  obtain ⟨z, hz0, d, hd, hz⟩ :=
    hg.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hz' : HasDerivAt z (fderiv ℝ (Z i) p q) 0 := by
    rw [heq, ← hz0]
    exact hz 0 ⟨sub_lt_self 0 hd, lt_add_of_pos_right 0 hd⟩
  obtain ⟨w, hw0, hw, hproj⟩ := chart_local_lift hZ hdet hz0 hz'
  have hstay := short_box hw hw0 hp hs hq h₁ h₁' h₂ h₂'
  have hin : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ Z i '' box r₁ r₂ := by
    filter_upwards [hstay, hproj.filter_mono nhdsWithin_le_nhds] with t ht he
    exact ⟨w t, ht, he⟩
  obtain ⟨b, hb, hb'⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp hin
  obtain ⟨e, he, heb⟩ := exists_between (lt_min hb hd)
  refine ⟨e, he, z, hz0, ?_, ?_⟩
  · intro t ht
    refine (hz t ⟨(sub_lt_self 0 hd).trans_le ht.1, ?_⟩).hasDerivWithinAt
    rw [zero_add]
    exact ht.2.trans_lt (lt_min_iff.mp heb).2
  · intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hz0]
      exact hx
    · exact mem_iUnion.mpr ⟨i, hb' ⟨h, ht.2.trans (lt_min_iff.mp heb).1.le⟩⟩
end Bio.prion_general_incidence_global_stability

namespace Tube

/-- Scalar and polynomial denominators are positive, with no gcd computation. -/
structure Fr where
  n : Int
  d : Int
  pos : 0 < d

def whole (z : Int) : Fr := ⟨z, 1, by decide⟩

instance : Add Fr := ⟨fun p q =>
  ⟨p.n*q.d + q.n*p.d, p.d*q.d, Int.mul_pos p.pos q.pos⟩⟩
instance : Mul Fr := ⟨fun p q => ⟨p.n*q.n, p.d*q.d, Int.mul_pos p.pos q.pos⟩⟩
instance : Neg Fr := ⟨fun p => ⟨-p.n, p.d, p.pos⟩⟩
instance : Sub Fr := ⟨fun p q => p + -q⟩

def Fr.lt (p q : Fr) : Bool := decide (p.n*q.d < q.n*p.d)
def Fr.le (p q : Fr) : Bool := decide (p.n*q.d ≤ q.n*p.d)
def Fr.mag (p : Fr) : Fr := ⟨p.n.natAbs, p.d, p.pos⟩
def Fr.up (p : Fr) : Nat := (-(-p.n / p.d)).toNat
def Fr.big (p q : Fr) : Fr := if p.le q then q else p

def plus : List Int → List Int → List Int
  | [], q => q
  | x :: p, [] => x :: p
  | x :: p, y :: q => (x+y) :: plus p q

def times (k : Int) (p : List Int) : List Int := p.map (fun x => k*x)

def mac (k : Int) : List Int → List Int → List Int
  | [], q => q
  | x :: p, [] => times k (x :: p)
  | x :: p, y :: q => (k*x+y) :: mac k p q

def conv : List Int → List Int → List Int
  | [], _ => []
  | x :: p, q => mac x q (0 :: conv p q)

def weighted : List Int → Int → List Int
  | [], _ => []
  | x :: p, i => i*x :: weighted p (i+1)

def mass : List Int → Int
  | [] => 0
  | x :: p => (x.natAbs : Int) + mass p

def atEnd (s : Int) : List Int → Int
  | [] => 0
  | x :: p => x + s * atEnd s p

structure Poly where
  c : List Int
  d : Int
  pos : 0 < d

instance : Add Poly := ⟨fun p q =>
  if p.d = q.d then ⟨plus p.c q.c, p.d, p.pos⟩ else
  ⟨plus (times q.d p.c) (times p.d q.c), p.d*q.d, Int.mul_pos p.pos q.pos⟩⟩
instance : Mul Poly := ⟨fun p q => ⟨conv p.c q.c, p.d*q.d, Int.mul_pos p.pos q.pos⟩⟩
def sc (a : Fr) (p : Poly) : Poly :=
  ⟨times a.n p.c, a.d*p.d, Int.mul_pos a.pos p.pos⟩
instance : Sub Poly := ⟨fun p q => p + sc (whole (-1)) q⟩

def constP (a : Fr) : Poly := ⟨[a.n], a.d, a.pos⟩
def pd (p : Poly) : Poly := ⟨weighted p.c.tail 1, p.d, p.pos⟩
def pc (p : Poly) : Fr := ⟨p.c.headD 0, p.d, p.pos⟩
def pn (p : Poly) : Fr := ⟨mass p.c, p.d, p.pos⟩
def tailN (p : Poly) : Fr := ⟨mass p.c.tail, p.d, p.pos⟩

def S : Int := 18446744073709551616
def fixed (x : Int) : Fr := ⟨x, S, by decide⟩

/-- Outer step has index j. Use ten steps starting at j = 1. -/
def horner (t : Fr) (j : Nat) : Nat → Int
  | 0 => S
  | k+1 => S + t.n * horner t (j+1) k / (t.d * 256 * (j : Int))

def base (t : Fr) : Int × Int :=
  let z := horner t 1 10
  (z-258, z+258)

def square (b : Int × Int) : Int × Int :=
  (b.1 * b.1 / S, -(-(b.2 * b.2) / S))

def squares (b : Int × Int) : Nat → Int × Int
  | 0 => b
  | i+1 => square (squares b i)

def bounds (t : Fr) := squares (base t) 8
def dom (t : Fr) := t.mag.le (whole 32) && decide (0 < (base t).1)
def valid (f : Poly) (D : Fr) := dom (pc f) && decide ((tailN f).up ≤ 5) &&
  D.le ⟨1,2,by decide⟩

def err0 (f p : Poly) (m : Fr) : Fr :=
  let b := bounds (pc f)
  ((pc p - m * fixed b.1).mag).big ((pc p - m * fixed b.2).mag)

def defect (f p : Poly) := pd p - p * pd f
def gain (f : Poly) := whole (3 ^ (tailN f).up)
def ce (f p : Poly) (m : Fr) := gain f * (err0 f p m + pn (defect f p))
def ee (f p : Poly) (m D : Fr) := whole 2 * ce f p m + pn p * (D*D)

structure Col (α : Type) where
  x : α
  m : α
  y : α

def Col.map {α β : Type} (f : α → β) (p : Col α) : Col β := ⟨f p.x, f p.m, f p.y⟩
def Col.zip {α β γ : Type} (f : α → β → γ) (p : Col α) (q : Col β) : Col γ :=
  ⟨f p.x q.x, f p.m q.m, f p.y q.y⟩
def dot {α : Type} [Mul α] [Add α] (p q : Col α) := p.x*q.x + p.m*q.m + p.y*q.y
def cross {α : Type} [Mul α] [Sub α] (p q : Col α) : Col α :=
  ⟨p.m*q.y-p.y*q.m, p.y*q.x-p.x*q.y, p.x*q.m-p.m*q.x⟩
def perm {α : Type} [Mul α] [Add α] (p q r : Col α) :=
  p.x*(q.m*r.y+q.y*r.m) + p.m*(q.y*r.x+q.x*r.y) + p.y*(q.x*r.m+q.m*r.x)

structure Row where
  h : Fr
  C : Col Poly
  U : Col Poly
  V : Col Poly
  E : Poly
  K : Poly
  W : Poly

def a : Fr := ⟨1,128,by decide⟩
def g : Fr := ⟨1,640,by decide⟩
def d1 := whole 1 - a*a
def ai := whole 128
def scale := whole 32768
def r : Fr := ⟨1,8192,by decide⟩
def w : Fr := ⟨1,32768,by decide⟩
def k₁ : Fr := ⟨15575,262144,by decide⟩
def k₂ : Fr := ⟨40939,262144,by decide⟩
def θ₁ : Fr := ⟨2103,262144,by decide⟩
def θ₂ : Fr := ⟨5527,262144,by decide⟩
def phase := θ₁*r + θ₂*w
def spread (p q : Poly) := r * pn p + w * pn q
def delta (R : Row) := Col.zip spread R.U R.V
def tangent (R : Row) := Col.map pd R.C
def drift (R : Row) := Col.zip spread (Col.map pd R.U) (Col.map pd R.V)

def inside (p : Poly) (D : Fr) (l u : Int) :=
  let b := tailN p + D
  (whole l).lt (pc p - b) && (pc p + b).lt (whole u)

def argW (R : Row) := sc g (R.C.x - R.C.y)
def widW (R : Row) := g * ((delta R).x + (delta R).y)
def domains (R : Row) :=
  valid R.C.x (delta R).x && valid R.C.y (delta R).y && valid (argW R) (widW R)

def dir (R : Row) (b : Col Poly) (t k : Fr) : Col Poly :=
  Col.zip (fun p c => pd p - sc t c - sc (R.h*k) p) b (tangent R)

def G (R : Row) := R.K * (constP R.h + sc a (tangent R).x)
def central (R : Row) : Col Poly :=
  let h := R.h
  let c := tangent R
  ⟨c.x - sc h R.C.m + sc (h*a) R.E + G R,
   c.m - constP h + sc (h*a) R.C.m + sc (h*d1) R.E,
   c.y - sc (h*ai) (R.W - constP (whole 1))⟩

def linear (R : Row) (b f : Col Poly) : Col Poly :=
  let h := R.h
  let ex := R.E * b.x
  ⟨f.x - sc h b.m + sc (h*a) ex + sc a (R.K * f.x) + G R * b.y,
   f.m + sc (h*a) b.m + sc (h*d1) ex,
   f.y - sc (h*g*ai) (R.W * (b.x - b.y))⟩

def remB (R : Row) (dx : Fr) : Col Fr :=
  let h := R.h
  let re := ee R.C.x R.E (whole 1) (delta R).x
  let rk := ee R.C.y R.K scale (delta R).y
  let rw := ee (argW R) R.W (whole 1) (widW R)
  ⟨h*a*re + (h + a*(pn (tangent R).x + dx))*rk + a*pn R.K*(delta R).y*dx,
   h*d1*re, h*ai*rw⟩

def eps (R : Row) : Col Fr :=
  let f := dir R R.U θ₁ k₁
  let j := dir R R.V θ₂ k₂
  let b := Col.zip spread (linear R R.U f) (linear R R.V j)
  let c := Col.zip (· + ·) (Col.map pn (central R)) b
  Col.zip (· + ·) (Col.zip (· + ·) c (remB R (spread f.x j.x))) (Col.map (phase * ·) (drift R))

def area (R : Row) := cross R.U R.V
def jac (R : Row) := dot (tangent R) (area R)
def low (R : Row) := (pc (jac R)).mag - tailN (jac R) - dot (drift R) (Col.map pn (area R))
def speed (R : Row) := Col.zip (· + ·) (Col.map pn (tangent R)) (drift R)
def faces (R : Row) :=
  (dot (eps R) (Col.map pn (area R))).lt (low R * (whole 1-phase)) &&
  (perm (speed R) (eps R) (Col.map pn R.V)).lt (low R * R.h * k₁ * r) &&
  (perm (speed R) (Col.map pn R.U) (eps R)).lt (low R * R.h * k₂ * w)

def check (R : Row) :=
  (whole 0).lt R.h &&
  inside R.C.x (delta R).x (-32) 4 &&
  inside R.C.m (delta R).m (-10) 10 &&
  inside R.C.y (delta R).y (-24) (-8) &&
  domains R && (whole 0).lt (low R) && faces R

def connect (p q : Poly) :=
  decide (atEnd 1 p.c * q.d = atEnd (-1) q.c * p.d)
def link (b c : Col Poly) := connect b.x c.x && connect b.m c.m && connect b.y c.y
def joined (P R : Row) := link P.C R.C && link P.U R.U && link P.V R.V
def test (P R : Row) := joined P R && check R

def grid (z : Int) : Fr := ⟨z, 281474976710656, by decide⟩
def dataP (p : List Int) : Poly := ⟨p, 281474976710656, by decide⟩

end Tube

namespace Tube
def recip (p : Fr) (h : 0 < p.n) : Fr := ⟨p.d,p.n,h⟩
def same (p q : Fr) := decide (p.n*q.d = q.n*p.d)
def tau := whole 2 * (a*a)
def M := recip (a*a) (by decide) + whole 1
def vmin := (⟨99,100,by decide⟩ : Fr) * recip (a*a + tau*M) (by decide)
def basicRatio := tau * recip (a*a) (by decide)
def twiceQ := whole 2 * recip (basicRatio + whole 512) (by decide)

/-- Fixed, non-row comparisons in the positive replay. -/
def analytic :=
  decide (2*2^56 < (8:Nat)^11*39916800) &&
  (whole 0).lt (a*a) && (a*a).lt (whole 1) &&
  same basicRatio (whole 2) && same (g * whole 640) (whole 1) &&
  same (whole 2 * a * scale) (whole 512) &&
  dom (whole (-6)) && (fixed (bounds (whole (-6))).2).lt twiceQ &&
  dom (whole (-5)) && twiceQ.lt (fixed (bounds (whole (-5))).1) &&
  dom (whole (-24)) && Fr.lt ⟨1,2^35,by decide⟩ (fixed (bounds (whole (-24))).1) &&
  dom (whole 28) && (fixed (bounds (whole 28)).2).lt (whole (2^41)) &&
  vmin.lt ((whole 1-a*(whole 10+a*whole 81))*recip tau (by decide)) &&
  ((whole 1+a*whole 10)*recip tau (by decide) + ⟨81,2,by decide⟩).lt M &&
  (whole 1-a*a*M).lt (whole 0) && (whole 0).lt (whole 1-(a*a+tau*M)*vmin) &&
  M.lt (M+whole 1) && (whole 2).lt (tau*M)

theorem basic_checked : analytic = true := by decide +kernel
end Tube

namespace Tube
noncomputable section
open Set

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def Fr.val (p : Fr) : ℝ := (p.n : ℝ) / p.d
theorem Fr.dp (p : Fr) : (0 : ℝ) < p.d := Int.cast_pos.mpr p.pos

@[simp] theorem val_whole (z : Int) : (whole z).val = (z : ℝ) := by
  simp [Fr.val, whole]

@[simp] theorem val_add (p q : Fr) : (p+q).val = p.val + q.val := by
  change ((↑(p.n*q.d + q.n*p.d) : ℝ) / ↑(p.d*q.d)) = _
  unfold Fr.val
  push_cast
  field_simp [p.dp.ne', q.dp.ne']

@[simp] theorem val_mul (p q : Fr) : (p*q).val = p.val * q.val := by
  change ((↑(p.n*q.n) : ℝ) / ↑(p.d*q.d)) = _
  unfold Fr.val
  push_cast
  rw [div_mul_div_comm]

@[simp] theorem val_neg (p : Fr) : (-p).val = -p.val := by
  change ((↑(-p.n) : ℝ) / p.d) = _
  rw [Fr.val, Int.cast_neg, neg_div]

@[simp] theorem val_sub (p q : Fr) : (p-q).val = p.val - q.val := by
  change (p + -q).val = _
  rw [val_add, val_neg, sub_eq_add_neg]

@[simp] theorem val_mag (p : Fr) : p.mag.val = |p.val| := by
  simp [Fr.mag, Fr.val, abs_div, abs_of_pos p.dp]

@[simp] theorem val_lt (p q : Fr) : p.lt q = true ↔ p.val < q.val := by
  rw [Fr.lt, decide_eq_true_eq, Fr.val, Fr.val, div_lt_div_iff₀ p.dp q.dp]
  norm_cast

@[simp] theorem val_le (p q : Fr) : p.le q = true ↔ p.val ≤ q.val := by
  rw [Fr.le, decide_eq_true_eq, Fr.val, Fr.val, div_le_div_iff₀ p.dp q.dp]
  norm_cast

@[simp] theorem val_big (p q : Fr) : (p.big q).val = max p.val q.val := by
  unfold Fr.big
  split
  next h => exact (max_eq_right ((val_le p q).mp h)).symm
  next h => exact (max_eq_left (le_of_not_ge (mt (val_le p q).mpr h))).symm

theorem floor_bounds (n d : Int) (hd : 0 < d) :
    (↑(n / d) : ℝ) ≤ (n : ℝ)/d ∧ (n : ℝ)/d < ↑(n / d) + 1 := by
  have eq : ⌊(n : ℝ)/d⌋ = n / d := by
    rw [Int.floor_div_cast_of_nonneg hd.le, Int.floor_intCast]
  rw [← eq]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem val_up (p : Fr) : p.val ≤ (p.up : ℝ) := by
  have hh := (floor_bounds (-p.n) p.d p.pos).1
  rw [Int.cast_neg, neg_div] at hh
  have hh' : -(-p.n / p.d) ≤ (p.up : Int) := by unfold Fr.up; omega
  have hh'' : (↑(-(-p.n / p.d)) : ℝ) ≤ ↑p.up := by exact_mod_cast hh'
  rw [Int.cast_neg] at hh''
  unfold Fr.val
  linarith

def σ : ℝ := S
theorem σpos : 0 < σ := by norm_num [σ, S]
@[simp] theorem fixed_val (z : Int) : (fixed z).val = (z : ℝ) / σ := rfl

/-- Exact, unrounded nested evaluation. -/
def nest (x : ℝ) (j : Nat) : Nat → ℝ
  | 0 => 1
  | k+1 => 1 + x / j * nest x (j+1) k

theorem nest_eq (x : ℝ) (j k : Nat) :
    Real.expNear j x (nest x (j+1) k) = Real.expNear (j+k) x 1 := by
  induction k generalizing j with
  | zero => simp only [nest, Nat.add_zero]
  | succ k ih =>
    rw [nest, Nat.cast_add, Nat.cast_one, ← Real.expNear_succ, ih, Nat.add_right_comm j 1 k,
        Nat.add_assoc]

theorem nest_exp (x : ℝ) (hx : |x| ≤ 1/8) :
    |Real.exp x - nest x 1 10| ≤ 256 / σ := by
  have eq : Real.expNear 11 x 0 = nest x 1 10 := by
    have e := nest_eq x 0 10
    rw [Real.expNear_zero] at e
    rw [e]
    change Real.expNear (10+1) x 0 = Real.expNear 10 x 1
    rw [Real.expNear_succ, mul_zero, add_zero]
  rw [← eq]
  refine (Real.exp_approx_end 10 11 x rfl (by linarith)).trans ?_
  have h := pow_le_pow_left₀ (abs_nonneg x) hx 11
  calc
    _ ≤ (1/8 : ℝ)^11 / ↑(Nat.factorial 11) * (((11 : Nat) + 1 : ℝ) / 11) := by
      norm_num [Nat.factorial] at h ⊢
      linarith
    _ ≤ _ := by norm_num [σ, S, Nat.factorial]

theorem round_step (t : Fr) (j : Nat) (hj : 0 < j) (z : Int) :
    |(↑(S + t.n*z/(t.d*256*(j:Int))) : ℝ) / σ -
      (1 + t.val/256/j * ((z:ℝ)/σ))| ≤ 1 / σ := by
  have hd : 0 < t.d*256*(j:Int) := by have := t.pos; positivity
  obtain ⟨hl,hu⟩ := floor_bounds (t.n*z) _ hd
  have eq : (↑(S + t.n*z/(t.d*256*(j:Int))) : ℝ) / σ -
      (1 + t.val/256/j * ((z:ℝ)/σ)) =
      ((↑(t.n*z/(t.d*256*(j:Int))) : ℝ) - ↑(t.n*z) / ↑(t.d*256*(j:Int))) / σ := by
    rw [Int.cast_add, show (S:ℝ) = σ from rfl, Fr.val]
    push_cast
    field_simp [t.dp.ne', σpos.ne']
    ring
  rw [eq, abs_div, abs_of_pos σpos]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) σpos.le

theorem horner_err (t : Fr) (ht : |t.val/256| ≤ 1/8) (j k : Nat) (hj : 0 < j) :
    |(↑(horner t j k) : ℝ)/σ - nest (t.val/256) j k| ≤ 2/σ := by
  induction k generalizing j with
  | zero =>
    rw [horner, nest, show (S:ℝ) = σ from rfl, div_self σpos.ne', sub_self, abs_zero]
    exact div_nonneg (by norm_num) σpos.le
  | succ k ih =>
    have e := ih (j+1) (by omega)
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hb : |t.val/256/j| ≤ 1/8 := by
      rw [abs_div, abs_of_pos (show (0:ℝ) < j by positivity), div_le_iff₀ (by positivity)]
      linarith
    rw [horner, nest]
    refine (abs_sub_le _ (1 + t.val/256/j * ((horner t (j+1) k:ℝ)/σ)) _).trans ?_
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
    refine (add_le_add (round_step t j hj _) (mul_le_mul hb e (abs_nonneg _) (by norm_num))).trans ?_
    norm_num [σ, S]

def Encl (b : Int × Int) (x : ℝ) := 0 ≤ (fixed b.1).val ∧
  (fixed b.1).val ≤ x ∧ x ≤ (fixed b.2).val

theorem base_ok (t : Fr) (ht : dom t = true) :
    Encl (base t) (Real.exp (t.val / 256)) := by
  simp only [dom, Bool.and_eq_true, val_le, val_mag, val_whole, decide_eq_true_eq] at ht
  have hx : |t.val/256| ≤ 1/8 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 256)]
    norm_num at ht
    linarith [ht.1]
  have hr := horner_err t hx 1 10 (by decide)
  rw [abs_sub_comm] at hr
  have e := (abs_sub_le (Real.exp (t.val/256)) (nest (t.val/256) 1 10)
      ((horner t 1 10 : ℝ) / σ)).trans
    (add_le_add (nest_exp _ hx) hr)
  refine ⟨div_nonneg (Int.cast_pos.mpr ht.2).le σpos.le, ?_⟩
  rw [abs_le, ← add_div, show (256:ℝ) + 2 = 258 by norm_num] at e
  simp only [base, fixed_val, Int.cast_add, Int.cast_sub, sub_div, add_div]
  norm_num
  constructor <;> linarith

theorem square_ok (b : Int × Int) (x : ℝ) (hx : Encl b x) : Encl (square b) (x^2) := by
  have hp : (0 : Int) < S := by decide
  have hl := (floor_bounds (b.1 * b.1) S hp).1
  have hu := (floor_bounds (-(b.2 * b.2)) S hp).1
  rw [Int.cast_mul] at hl
  rw [Int.cast_neg, Int.cast_mul, neg_div] at hu
  have hx0 := hx.1.trans hx.2.1
  have sq (z : Int) : ((z : ℝ) * z / ↑S) / σ = (fixed z).val ^ 2 := by
    rw [fixed_val, show (S:ℝ) = σ from rfl, div_pow]
    ring
  have hl0 : (0 : ℝ) ≤ ↑(b.1 * b.1 / S) := by
    exact_mod_cast Int.ediv_nonneg (mul_self_nonneg b.1) hp.le
  refine ⟨div_nonneg hl0 σpos.le, ?_, ?_⟩
  · exact (div_le_div_of_nonneg_right hl σpos.le).trans
      ((sq b.1).le.trans (pow_le_pow_left₀ hx.1 hx.2.1 2))
  · refine (pow_le_pow_left₀ hx0 hx.2.2 2).trans ?_
    rw [← sq, square, fixed_val, Int.cast_neg]
    exact div_le_div_of_nonneg_right (by linarith) σpos.le

theorem squares_ok (b : Int × Int) (x : ℝ) (hx : Encl b (Real.exp x)) (i : Nat) :
    Encl (squares b i) (Real.exp (2^i * x)) := by
  induction i with
  | zero => simpa [squares]
  | succ i ih =>
    rw [squares, pow_succ, mul_comm _ (2:ℝ), mul_assoc, two_mul, Real.exp_add, ← sq]
    exact square_ok _ _ ih

theorem bounds_ok (t : Fr) (ht : dom t = true) :
    Encl (bounds t) (Real.exp t.val) := by
  have h := squares_ok _ _ (base_ok t ht) 8
  rwa [show (2:ℝ)^8 * (t.val/256) = t.val by ring] at h
end
end Tube

namespace Tube
noncomputable section
open Set
set_option maxHeartbeats 600000

def raw : List Int → ℝ → ℝ
  | [], _ => 0
  | z :: p, s => z + s * raw p s

def ev (p : Poly) (s : ℝ) : ℝ := raw p.c s / p.d
theorem Poly.dp (p : Poly) : (0 : ℝ) < p.d := Int.cast_pos.mpr p.pos

theorem raw_plus (p q : List Int) (s : ℝ) :
    raw (plus p q) s = raw p s + raw q s := by
  induction p generalizing q with
  | nil => simp [plus, raw]
  | cons x p ih =>
    cases q with
    | nil => simp [plus, raw]
    | cons y q => rw [plus, raw, raw, raw, ih, Int.cast_add]; ring

theorem raw_times (a : Int) (p : List Int) (s : ℝ) :
    raw (times a p) s = a * raw p s := by
  unfold times
  induction p with
  | nil => simp [raw]
  | cons x p ih => rw [List.map_cons, raw, raw, ih, Int.cast_mul]; ring

theorem raw_mac (k : Int) (p q : List Int) (s : ℝ) :
    raw (mac k p q) s = k * raw p s + raw q s := by
  induction p generalizing q with
  | nil => simp [mac, raw]
  | cons x p ih =>
    cases q with
    | nil => simp only [mac, raw_times, raw, add_zero]
    | cons y q => rw [mac, raw, raw, raw, ih, Int.cast_add, Int.cast_mul]; ring

theorem raw_conv (p q : List Int) (s : ℝ) :
    raw (conv p q) s = raw p s * raw q s := by
  induction p with
  | nil => simp [raw, conv]
  | cons x p ih => rw [conv, raw_mac, raw, raw, ih, Int.cast_zero]; ring

@[simp] theorem ev_add (p q : Poly) (s : ℝ) : ev (p+q) s = ev p s + ev q s := by
  change ev (if p.d = q.d then ⟨plus p.c q.c, p.d, p.pos⟩ else
    ⟨plus (times q.d p.c) (times p.d q.c), p.d*q.d, Int.mul_pos p.pos q.pos⟩) s = _
  split
  next h => simp only [ev, raw_plus, h, add_div]
  next =>
    simp only [ev, raw_plus, raw_times, Int.cast_mul]
    field_simp [p.dp.ne', q.dp.ne']

@[simp] theorem ev_mul (p q : Poly) (s : ℝ) : ev (p*q) s = ev p s * ev q s := by
  change raw (conv p.c q.c) s / ↑(p.d*q.d) = _
  rw [raw_conv, Int.cast_mul, ev, ev, div_mul_div_comm]

@[simp] theorem ev_sc (b : Fr) (p : Poly) (s : ℝ) : ev (sc b p) s = b.val * ev p s := by
  simp only [sc, ev, Fr.val, raw_times, Int.cast_mul, div_mul_div_comm]

@[simp] theorem ev_sub (p q : Poly) (s : ℝ) : ev (p-q) s = ev p s - ev q s := by
  change ev (p + sc (whole (-1)) q) s = _
  simp [sub_eq_add_neg]

@[simp] theorem ev_const (b : Fr) (s : ℝ) : ev (constP b) s = b.val := by
  simp [Fr.val, constP, ev, raw]

@[simp] theorem ev_zero (p : Poly) : ev p 0 = (pc p).val := by
  simp only [ev, pc, Fr.val]
  cases p.c <;> simp [raw]

theorem raw_weighted (p : List Int) (i : Int) (s : ℝ) :
    raw (weighted p (i+1)) s = raw p s + raw (weighted p i) s := by
  induction p generalizing i with
  | nil => simp [weighted, raw]
  | cons x p ih =>
    simp only [weighted, raw, Int.cast_mul, Int.cast_add, Int.cast_one]
    rw [ih (i+1)]
    ring

theorem raw_deriv (p : List Int) (s : ℝ) :
    HasDerivAt (raw p) (raw (weighted p.tail 1) s) s := by
  induction p with
  | nil => simpa [raw, weighted] using (hasDerivAt_const s (0:ℝ))
  | cons x p ih =>
    have e : raw (weighted p 1) s = raw p s + s * raw (weighted p.tail 1) s := by
      rw [show (1:Int) = 0+1 by rfl, raw_weighted]
      cases p <;> simp [weighted, raw]
    rw [List.tail_cons, e]
    simpa only [zero_add, one_mul] using!
      (hasDerivAt_const s (x : ℝ)).add ((hasDerivAt_id' s).mul ih)

theorem ev_deriv (p : Poly) (s : ℝ) : HasDerivAt (ev p) (ev (pd p) s) s :=
  (raw_deriv p.c s).div_const (p.d : ℝ)

theorem raw_smooth (p : List Int) : ContDiff ℝ 2 (raw p) := by
  induction p with
  | nil => exact contDiff_const
  | cons x p ih => exact contDiff_const.add (contDiff_id.mul ih)

theorem ev_smooth (p : Poly) : ContDiff ℝ 2 (ev p) :=
  (raw_smooth p.c).div_const _

theorem ab_add {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x+y| ≤ X+Y :=
  (abs_add_le _ _).trans (add_le_add hx hy)

theorem ab_sub {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x-y| ≤ X+Y := by
  rw [sub_eq_add_neg]
  exact ab_add hx (by rwa [abs_neg])

theorem ab_mul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x*y| ≤ X*Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem ab_self {x : ℝ} (hx : 0 ≤ x) : |x| ≤ x := (abs_of_nonneg hx).le

theorem raw_bound (p : List Int) {s : ℝ} (hs : |s| ≤ 1) :
    |raw p s| ≤ (mass p : ℝ) := by
  induction p with
  | nil => simp [raw, mass]
  | cons x p ih =>
    rw [raw, mass, Int.cast_add]
    exact ab_add (by simp) (by simpa only [one_mul] using ab_mul hs ih)

theorem ev_bound (p : Poly) {s : ℝ} (hs : |s| ≤ 1) : |ev p s| ≤ (pn p).val := by
  rw [ev, abs_div, abs_of_pos p.dp]
  exact div_le_div_of_nonneg_right (raw_bound p.c hs) p.dp.le

theorem pn_nn (p : Poly) : 0 ≤ (pn p).val :=
  (abs_nonneg _).trans (ev_bound p (s:=0) (by simp))

/-- The extra factor q keeps the tail estimate sharp even when s is negative. -/
theorem raw_change (p : List Int) {s t : ℝ} (hs : |s| ≤ 1) (ht : t ∈ Icc (0:ℝ) 1)
    (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
    |raw p s - q * raw p (t*s)| ≤ (mass p : ℝ) := by
  induction p generalizing q with
  | nil => simp [raw, mass]
  | cons x p ih =>
    rw [raw, raw, mass, Int.cast_add,
      show (x:ℝ) + s*raw p s - q*(x + t*s*raw p (t*s)) =
        x * (1-q) + s * (raw p s - q*t * raw p (t*s)) by ring]
    have hq' : |1-q| ≤ 1 := abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
    have hqt : q*t ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg hq.1 ht.1, mul_le_one₀ hq.2 ht.1 ht.2⟩
    refine ab_add ?_ ?_
    · simpa using ab_mul (le_refl |(x:ℝ)|) hq'
    · simpa only [one_mul] using ab_mul hs (ih _ hqt)

theorem ev_change (p : Poly) {s t : ℝ} (hs : |s| ≤ 1) (ht : t ∈ Icc (0:ℝ) 1) :
    |ev p s - ev p (t*s)| ≤ (tailN p).val := by
  rw [ev, ev, ← sub_div, abs_div, abs_of_pos p.dp]
  apply div_le_div_of_nonneg_right _ p.dp.le
  change |raw p.c s - raw p.c (t*s)| ≤ ↑(mass p.c.tail)
  cases p.c with
  | nil => simp [raw, mass]
  | cons x l =>
    rw [raw, raw, add_sub_add_left_eq_sub, mul_comm t s, mul_assoc, ← mul_sub, mul_comm s t]
    simpa only [one_mul, List.tail_cons] using ab_mul hs (raw_change l hs ht t ht)

theorem ev_tail (p : Poly) {s : ℝ} (hs : |s| ≤ 1) :
    |ev p s - (pc p).val| ≤ (tailN p).val := by
  simpa using ev_change p (t:=0) hs (by simp)

theorem ev_lower (p : Poly) {s : ℝ} (hs : |s| ≤ 1) :
    |(pc p).val| - (tailN p).val ≤ |ev p s| := by
  have b := ab_sub (le_refl |ev p s|) (ev_tail p hs)
  rw [sub_sub_cancel] at b
  linarith

end
end Tube

namespace Tube
noncomputable section
open Set
set_option maxHeartbeats 600000

theorem err0_ok (f p : Poly) (m : Fr) (hm : 0 ≤ m.val) (ht : dom (pc f) = true) :
    |m.val * Real.exp (pc f).val - (pc p).val| ≤ (err0 f p m).val := by
  obtain ⟨_, hl, hu⟩ := bounds_ok _ ht
  simp only [err0, val_big, val_mag, val_sub, val_mul]
  have lo := mul_le_mul_of_nonneg_left hl hm
  have hi := mul_le_mul_of_nonneg_left hu hm
  apply abs_le.mpr
  constructor
  · have h := (le_abs_self ((pc p).val - m.val*(fixed (bounds (pc f)).1).val)).trans
      (le_max_left _ |(pc p).val - m.val*(fixed (bounds (pc f)).2).val|)
    linarith
  · exact (show m.val * Real.exp (pc f).val - (pc p).val ≤
        -((pc p).val - m.val * (fixed (bounds (pc f)).2).val) by linarith).trans
      ((neg_le_abs _).trans (le_max_right _ _))

theorem factor_bound (f : Poly) {s t : ℝ} (hs : |s| ≤ 1) (ht : t ∈ Icc (0:ℝ) 1) :
    |Real.exp (ev f s - ev f (t*s))| ≤ (gain f).val := by
  rw [Real.abs_exp, gain, val_whole, Int.cast_pow, Int.cast_ofNat]
  have e := (le_abs_self _).trans ((ev_change f hs ht).trans (val_up (tailN f)))
  refine (Real.exp_le_exp.mpr e).trans ?_
  rw [← mul_one ((tailN f).up : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

def adjusted (f p : Poly) (s t : ℝ) :=
  ev p (t*s) * Real.exp (ev f s - ev f (t*s))

theorem adjusted_deriv (f p : Poly) (s t : ℝ) :
    HasDerivAt (adjusted f p s)
      (Real.exp (ev f s - ev f (t*s)) * ev (defect f p) (t*s) * s) t := by
  have l : HasDerivAt (fun x => x*s) s t := by
    simpa using (hasDerivAt_id' t).mul_const s
  have h := ((ev_deriv p (t*s)).comp t l).mul
    (((ev_deriv f (t*s)).comp t l).const_sub (ev f s)).exp
  simp only [defect, ev_sub, ev_mul]
  convert h using 1
  <;> first | rfl | (simp only [Function.comp_apply]; ring)

theorem adjusted_bound (f p : Poly) {s : ℝ} (hs : |s| ≤ 1) :
    |ev p s - (pc p).val * Real.exp (ev f s - (pc f).val)| ≤
      (gain f).val * (pn (defect f p)).val := by
  have h : ‖adjusted f p s 1 - adjusted f p s 0‖ ≤ (gain f).val * (pn (defect f p)).val := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ => (adjusted_deriv f p s t).hasDerivWithinAt) ?_
    intro t ht
    have hu : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hts : |t*s| ≤ 1 := by
      simpa only [one_mul] using ab_mul (show |t| ≤ 1 by rw [abs_of_nonneg ht.1]; exact hu.2) hs
    rw [Real.norm_eq_abs]
    simpa only [mul_one] using
      ab_mul (ab_mul (factor_bound f hs hu) (ev_bound (defect f p) hts)) hs
  simpa [adjusted, Real.norm_eq_abs] using h

theorem exp_center (f p : Poly) (m : Fr) (hm : 0 ≤ m.val) (ht : dom (pc f) = true)
    {s : ℝ} (hs : |s| ≤ 1) :
    |m.val * Real.exp (ev f s) - ev p s| ≤ (ce f p m).val := by
  have b := factor_bound f hs (t:=0) (by simp)
  rw [zero_mul, ev_zero] at b
  have h := ab_sub (ab_mul b (err0_ok f p m hm ht)) (adjusted_bound f p hs)
  rw [ce, val_mul, val_add, mul_add]
  have e : Real.exp (ev f s) = Real.exp (ev f s - (pc f).val) * Real.exp (pc f).val := by
    rw [← Real.exp_add, sub_add_cancel]
  rw [e]
  convert h using 2
  ring

/-- Transverse error bound (3), with the exact scalar computed by the checker. -/
theorem exp_tube (f p : Poly) (m D : Fr) (hm : 0 ≤ m.val) (ht : valid f D = true)
    {s b : ℝ} (hs : |s| ≤ 1) (hb : |b| ≤ D.val) :
    |m.val * Real.exp (ev f s + b) - ev p s * (1+b)| ≤ (ee f p m D).val := by
  simp only [valid, Bool.and_eq_true, val_le] at ht
  have hD : D.val ≤ 1/2 := by simpa [Fr.val] using ht.2
  have h1 : |b| ≤ 1 := by linarith
  have he : |Real.exp b| ≤ 2 := by
    rw [Real.abs_exp]
    linarith [(abs_le.mp (Real.abs_exp_sub_one_le h1)).2]
  have hl : |Real.exp b - 1 - b| ≤ D.val * D.val := by
    refine (Real.abs_exp_sub_one_sub_id_le h1).trans ?_
    rw [← sq_abs, sq]
    exact mul_self_le_mul_self (abs_nonneg _) hb
  have e := ab_add (ab_mul he (exp_center f p m hm ht.1.1 hs))
    (ab_mul (ev_bound p hs) hl)
  simp only [ee, val_add, val_mul, val_whole, Int.cast_ofNat, Real.exp_add]
  convert e using 2
  ring

end
end Tube

namespace Tube
noncomputable section
set_option maxHeartbeats 600000

structure Pt where
  s : ℝ
  u : ℝ
  v : ℝ
  hs : |s| ≤ 1
  hu : |u| ≤ r.val
  hv : |v| ≤ w.val

theorem a_nn : 0 ≤ a.val := by norm_num [Fr.val, a]
theorem g_nn : 0 ≤ g.val := by norm_num [Fr.val, g]
theorem d1_nn : 0 ≤ d1.val := by
  rw [d1, val_sub, val_whole, val_mul]
  norm_num [a, Fr.val]
theorem k₁_pos : 0 < k₁.val := by norm_num [k₁, Fr.val]
theorem k₂_pos : 0 < k₂.val := by norm_num [k₂, Fr.val]
theorem r_pos : 0 < r.val := by norm_num [r, Fr.val]
theorem w_pos : 0 < w.val := by norm_num [w, Fr.val]

def values (p : Col Poly) (s : ℝ) : Col ℝ := Col.map (fun q => ev q s) p
def sizes (p : Col Poly) := Col.map pn p
def plus3 (p q : Col ℝ) : Col ℝ := Col.zip (· + ·) p q
def minus3 (p q : Col ℝ) : Col ℝ := Col.zip (· - ·) p q
def by3 (t : ℝ) (p : Col ℝ) := Col.map (t * ·) p

structure Bnd (x : Col ℝ) (b : Col Fr) : Prop where
  xle : |x.x| ≤ b.x.val
  mle : |x.m| ≤ b.m.val
  yle : |x.y| ≤ b.y.val

theorem col_ext {α : Type} {p q : Col α} (x : p.x = q.x) (m : p.m = q.m) (y : p.y = q.y) :
    p = q := by cases p; cases q; congr

theorem Bnd.add {x y : Col ℝ} {a b : Col Fr} (h : Bnd x a) (k : Bnd y b) :
    Bnd (plus3 x y) (Col.zip (· + ·) a b) := by
  constructor <;> simp only [plus3, Col.zip, val_add]
  · exact ab_add h.xle k.xle
  · exact ab_add h.mle k.mle
  · exact ab_add h.yle k.yle

theorem Bnd.mul {x : Col ℝ} {a : Col Fr} {t : ℝ} {b : Fr} (h : Bnd x a) (k : |t| ≤ b.val) :
    Bnd (by3 t x) (Col.map (b * ·) a) := by
  constructor <;> simp only [by3, Col.map, val_mul]
  · exact ab_mul k h.xle
  · exact ab_mul k h.mle
  · exact ab_mul k h.yle

theorem values_bound (p : Col Poly) (t : Pt) : Bnd (values p t.s) (sizes p) :=
  ⟨ev_bound _ t.hs, ev_bound _ t.hs, ev_bound _ t.hs⟩

def offsets (b c : Col Poly) (s u v : ℝ) :=
  plus3 (by3 u (values b s)) (by3 v (values c s))

def combine (p b c : Col Poly) (s u v : ℝ) :=
  plus3 (values p s) (offsets b c s u v)

theorem offsets_bound (b c : Col Poly) (t : Pt) :
    Bnd (offsets b c t.s t.u t.v) (Col.zip spread b c) :=
  ((values_bound b t).mul t.hu).add ((values_bound c t).mul t.hv)

theorem combine_bound (p b c : Col Poly) (t : Pt) :
    Bnd (combine p b c t.s t.u t.v) (Col.zip (· + ·) (sizes p) (Col.zip spread b c)) :=
  (values_bound p t).add (offsets_bound b c t)

def point (R : Row) (t : Pt) := combine R.C R.U R.V t.s t.u t.v
def inc (R : Row) (t : Pt) := offsets R.U R.V t.s t.u t.v
def A (R : Row) (t : Pt) := combine (tangent R) (Col.map pd R.U) (Col.map pd R.V) t.s t.u t.v
def U (R : Row) (t : Pt) := values R.U t.s
def V (R : Row) (t : Pt) := values R.V t.s
def act (p q r v : Col ℝ) := plus3 (by3 v.x p) (plus3 (by3 v.m q) (by3 v.y r))
def det (p q r : Col ℝ) := dot p (cross q r)
def J (R : Row) (t : Pt) := act (A R t) (U R t) (V R t)
def jacVal (R : Row) (t : Pt) := det (A R t) (U R t) (V R t)

theorem inside_ok {p : Poly} {D : Fr} {l u : Int} {x s : ℝ}
    (h : inside p D l u = true) (hs : |s| ≤ 1) (hx : |x| ≤ D.val) :
    (l : ℝ) < ev p s + x ∧ ev p s + x < (u : ℝ) := by
  simp only [inside, Bool.and_eq_true, val_lt, val_whole, val_sub, val_add] at h
  have b := abs_le.mp (ev_tail p hs)
  rw [abs_le] at hx
  constructor <;> linarith

structure Verified (R : Row) : Prop where
  hpos : 0 < R.h.val
  boxX : inside R.C.x (delta R).x (-32) 4 = true
  boxH : inside R.C.m (delta R).m (-10) 10 = true
  boxY : inside R.C.y (delta R).y (-24) (-8) = true
  eok : valid R.C.x (delta R).x = true
  kok : valid R.C.y (delta R).y = true
  wok : valid (argW R) (widW R) = true
  positive : 0 < (low R).val
  phaseTest : (dot (eps R) (sizes (area R))).val < (low R).val * (1-phase.val)
  uTest : (perm (speed R) (eps R) (sizes R.V)).val < (low R).val * R.h.val * k₁.val * r.val
  vTest : (perm (speed R) (sizes R.U) (eps R)).val < (low R).val * R.h.val * k₂.val * w.val

theorem verify (R : Row) (h : check R = true) : Verified R := by
  simp only [check, faces, domains, Bool.and_eq_true, val_lt, val_whole, val_mul,
    val_sub, Int.cast_one, Int.cast_zero] at h
  obtain ⟨⟨⟨⟨⟨⟨hp, hx⟩, hh⟩, hy⟩, ⟨⟨he,hk⟩,hw⟩⟩, hl⟩, ⟨⟨ht,hu⟩, hv⟩⟩ := h
  exact ⟨hp,hx,hh,hy,he,hk,hw,hl,ht,hu,hv⟩

theorem range_ok (R : Row) (t : Pt) (h : Verified R) :
    (-32 < (point R t).x ∧ (point R t).x < 4) ∧
    (-10 < (point R t).m ∧ (point R t).m < 10) ∧
    (-24 < (point R t).y ∧ (point R t).y < -8) := by
  have b := offsets_bound R.U R.V t
  exact ⟨by simpa only [Int.cast_neg, Int.cast_ofNat] using! inside_ok h.boxX t.hs b.xle,
    by simpa only [Int.cast_neg, Int.cast_ofNat] using! inside_ok h.boxH t.hs b.mle,
    by simpa only [Int.cast_neg, Int.cast_ofNat] using! inside_ok h.boxY t.hs b.yle⟩

theorem dot_bound {x y : Col ℝ} {b c : Col Fr} (hx : Bnd x b) (hy : Bnd y c) :
    |dot x y| ≤ (dot b c).val := by
  simp only [dot, val_add, val_mul]
  exact ab_add (ab_add (ab_mul hx.xle hy.xle) (ab_mul hx.mle hy.mle)) (ab_mul hx.yle hy.yle)

theorem det_bound {x y z : Col ℝ} {a b c : Col Fr} (hx : Bnd x a) (hy : Bnd y b)
    (hz : Bnd z c) : |det x y z| ≤ (perm a b c).val := by
  simp only [perm, det, dot, cross, val_add, val_mul]
  exact ab_add (ab_add
    (ab_mul hx.xle (ab_sub (ab_mul hy.mle hz.yle) (ab_mul hy.yle hz.mle)))
    (ab_mul hx.mle (ab_sub (ab_mul hy.yle hz.xle) (ab_mul hy.xle hz.yle))))
    (ab_mul hx.yle (ab_sub (ab_mul hy.xle hz.mle) (ab_mul hy.mle hz.xle)))

theorem area_eq (R : Row) (t : Pt) : values (area R) t.s = cross (U R t) (V R t) := by
  simp only [area, U, V, values, Col.map, cross, ev_sub, ev_mul]

theorem jac_lower (R : Row) (t : Pt) : (low R).val ≤ |jacVal R t| := by
  let d := offsets (Col.map pd R.U) (Col.map pd R.V) t.s t.u t.v
  have h : |dot d (values (area R) t.s)| ≤ (dot (drift R) (sizes (area R))).val :=
    dot_bound (offsets_bound _ _ t) (values_bound _ t)
  have he : jacVal R t - dot d (values (area R) t.s) = ev (jac R) t.s := by
    unfold jacVal det A combine
    rw [← area_eq]
    simp only [jac, dot, plus3, Col.zip, values, Col.map, ev_add, ev_mul, d]
    ring
  have e := ab_sub (le_refl |jacVal R t|) h
  rw [he] at e
  rw [low, val_sub, val_sub, val_mag]
  exact sub_le_iff_le_add.mpr ((ev_lower _ t.hs).trans e)

end
end Tube

namespace Tube
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def eX (z : Col ℝ) := Real.exp z.x
def kY (z : Col ℝ) := scale.val * Real.exp z.y
def wXY (z : Col ℝ) := Real.exp (g.val * (z.x - z.y))
def field3 (z : Col ℝ) : Col ℝ :=
  ⟨(z.m - a.val * eX z - kY z) / (1 + a.val * kY z),
   1 - a.val*z.m - d1.val*eX z, ai.val * (wXY z - 1)⟩

def eErr (R : Row) (t : Pt) := eX (point R t) - ev R.E t.s * (1+(inc R t).x)
def kErr (R : Row) (t : Pt) := kY (point R t) - ev R.K t.s * (1+(inc R t).y)
def wErr (R : Row) (t : Pt) :=
  wXY (point R t) - ev R.W t.s * (1 + g.val * ((inc R t).x - (inc R t).y))

theorem e_bound (R : Row) (t : Pt) (h : Verified R) :
    |eErr R t| ≤ (ee R.C.x R.E (whole 1) (delta R).x).val := by
  have b := exp_tube _ R.E (whole 1) _ (by simp) h.eok t.hs (offsets_bound R.U R.V t).xle
  rw [val_whole, Int.cast_one, one_mul] at b
  exact b

theorem k_bound (R : Row) (t : Pt) (h : Verified R) :
    |kErr R t| ≤ (ee R.C.y R.K scale (delta R).y).val :=
  exp_tube _ _ _ _ (by norm_num [scale]) h.kok t.hs (offsets_bound R.U R.V t).yle

theorem w_bound (R : Row) (t : Pt) (h : Verified R) :
    |wErr R t| ≤ (ee (argW R) R.W (whole 1) (widW R)).val := by
  have d := offsets_bound R.U R.V t
  have hb : |g.val * ((inc R t).x - (inc R t).y)| ≤ (widW R).val := by
    rw [widW, val_mul, val_add]
    exact ab_mul (ab_self g_nn) (ab_sub d.xle d.yle)
  have b := exp_tube _ R.W (whole 1) _ (by simp) h.wok t.hs hb
  have eq : ev (argW R) t.s + g.val * ((inc R t).x - (inc R t).y) =
      g.val * ((point R t).x - (point R t).y) := by
    simp only [point, combine, inc, argW, plus3, Col.zip, values, Col.map, ev_sc, ev_sub]
    ring
  rw [val_whole, Int.cast_one, one_mul, eq] at b
  exact b

def f₁ (R : Row) := dir R R.U θ₁ k₁
def f₂ (R : Row) := dir R R.V θ₂ k₂
def lin (R : Row) (t : Pt) := combine (tangent R) (f₁ R) (f₂ R) t.s t.u t.v
def dx (R : Row) := spread (f₁ R).x (f₂ R).x
def p₁ (R : Row) := linear R R.U (f₁ R)
def p₂ (R : Row) := linear R R.V (f₂ R)
def approx (R : Row) (t : Pt) := combine (central R) (p₁ R) (p₂ R) t.s t.u t.v
def major (R : Row) := Col.zip (· + ·) (sizes (central R)) (Col.zip spread (p₁ R) (p₂ R))
def target (R : Row) (t : Pt) := by3 R.h.val (field3 (point R t))
def extraX (R : Row) (t : Pt) :=
  R.h.val*a.val*eErr R t + (R.h.val + a.val*(lin R t).x)*kErr R t +
  a.val * ev R.K t.s * (inc R t).y * (offsets (f₁ R) (f₂ R) t.s t.u t.v).x

theorem approx_bound (R : Row) (t : Pt) : Bnd (approx R t) (major R) :=
  combine_bound _ _ _ t

theorem extraX_bound (R : Row) (t : Pt) (h : Verified R) :
    |extraX R t| ≤ (remB R (dx R)).x.val := by
  simp only [remB, val_add, val_mul, extraX]
  have dl : |(lin R t).x| ≤ (pn (tangent R).x).val + (dx R).val := by
    rw [← val_add]
    exact (combine_bound (tangent R) (f₁ R) (f₂ R) t).xle
  have ha := ab_self a_nn
  have hh := ab_self h.hpos.le
  exact ab_add
    (ab_add (ab_mul (ab_mul hh ha) (e_bound R t h))
      (ab_mul (ab_add hh (ab_mul ha dl)) (k_bound R t h)))
    (ab_mul (ab_mul (ab_mul ha (ev_bound R.K t.hs)) (offsets_bound R.U R.V t).yle)
      (offsets_bound (f₁ R) (f₂ R) t).xle)

theorem remove_weight {x h H a e k B : ℝ} (hk : 0 ≤ a*k)
    (b : |x - h*H + h*a*e + (h+a*x)*k| ≤ B) :
    |x - h*((H-a*e-k)/(1+a*k))| ≤ B := by
  have hpos : 0 < 1+a*k := by linarith
  have eq : x - h*((H-a*e-k)/(1+a*k)) =
      (x - h*H + h*a*e + (h+a*x)*k)/(1+a*k) := by field_simp; ring
  rw [eq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact b.trans (le_mul_of_one_le_right ((abs_nonneg _).trans b) (by linarith))

theorem residual_linear (R : Row) (t : Pt) (h : Verified R) :
    Bnd (minus3 (lin R t) (target R t)) (Col.zip (· + ·) (major R) (remB R (dx R))) := by
  have b := approx_bound R t
  have hh := ab_self h.hpos.le
  constructor
  · change |(lin R t).x - R.h.val * (field3 (point R t)).x| ≤
      ((major R).x + (remB R (dx R)).x).val
    rw [val_add, field3]
    apply remove_weight (mul_nonneg a_nn
      (show 0 ≤ kY (point R t) by unfold kY; exact mul_nonneg (by norm_num [scale]) (Real.exp_pos _).le))
    refine le_trans (le_of_eq ?_) (ab_add b.xle (extraX_bound R t h))
    congr 1
    simp only [extraX, eErr, kErr, lin, point, inc, approx, combine, offsets, plus3, by3,
      Col.zip, values, Col.map, central, p₁, p₂, linear, G, ev_add, ev_sub, ev_mul, ev_sc,
      ev_const, val_mul]
    ring
  · change |(lin R t).m - R.h.val * (field3 (point R t)).m| ≤
      ((major R).m + (remB R (dx R)).m).val
    rw [val_add]
    have eb : |R.h.val*d1.val*eErr R t| ≤ (remB R (dx R)).m.val := by
      simp only [remB, val_mul]
      exact ab_mul (ab_mul hh (ab_self d1_nn)) (e_bound R t h)
    refine le_trans (le_of_eq ?_) (ab_add b.mle eb)
    congr 1
    simp only [field3, eErr, lin, point, inc, approx, combine, offsets, plus3, by3,
      Col.zip, values, Col.map, central, p₁, p₂, linear, ev_add, ev_sub, ev_mul, ev_sc,
      ev_const, val_mul]
    ring
  · change |(lin R t).y - R.h.val * (field3 (point R t)).y| ≤
      ((major R).y + (remB R (dx R)).y).val
    rw [val_add]
    have wb : |R.h.val*ai.val*wErr R t| ≤ (remB R (dx R)).y.val := by
      simp only [remB, val_mul]
      exact ab_mul (ab_mul hh (ab_self (by norm_num [ai]))) (w_bound R t h)
    refine le_trans (le_of_eq ?_) (ab_sub b.yle wb)
    congr 1
    simp only [field3, wErr, lin, point, inc, approx, combine, offsets, plus3, by3,
      Col.zip, values, Col.map, central, p₁, p₂, linear, ev_add, ev_sub, ev_mul, ev_sc,
      ev_const, val_mul, val_whole, Int.cast_one]
    ring

def tilt (t : Pt) := θ₁.val*t.u + θ₂.val*t.v
def pred (R : Row) (t : Pt) : Col ℝ :=
  ⟨1-tilt t, -(R.h.val*k₁.val)*t.u, -(R.h.val*k₂.val)*t.v⟩
def quad (R : Row) (t : Pt) :=
  by3 (-tilt t) (offsets (Col.map pd R.U) (Col.map pd R.V) t.s t.u t.v)
def residualVec (R : Row) (t : Pt) := minus3 (J R t (pred R t)) (target R t)

theorem tilt_bound (t : Pt) : |tilt t| ≤ phase.val := by
  rw [phase, val_add, val_mul, val_mul]
  exact ab_add (ab_mul (ab_self (by norm_num [θ₁, Fr.val])) t.hu)
    (ab_mul (ab_self (by norm_num [θ₂, Fr.val])) t.hv)

theorem quad_eq (R : Row) (t : Pt) :
    J R t (pred R t) = plus3 (lin R t) (quad R t) := by
  apply col_ext <;>
    simp only [J, act, pred, A, U, V, lin, f₁, f₂, quad, dir, combine, offsets,
      plus3, by3, values, Col.zip, Col.map, tilt, ev_sub, ev_sc, val_mul] <;> ring

/-- Componentwise estimate (4) for the defect of the predicted velocity. -/
theorem residual (R : Row) (t : Pt) (h : Verified R) :
    Bnd (residualVec R t) (eps R) := by
  have e : residualVec R t = plus3 (minus3 (lin R t) (target R t)) (quad R t) := by
    rw [residualVec, quad_eq]
    apply col_ext <;> simp only [plus3, minus3, Col.zip] <;> ring
  have tq : |-tilt t| ≤ phase.val := by rw [abs_neg]; exact tilt_bound t
  rw [e]
  exact (residual_linear R t h).add
    ((offsets_bound (Col.map pd R.U) (Col.map pd R.V) t).mul tq)

end
end Tube

namespace Tube
noncomputable section
set_option maxHeartbeats 900000

def solve (p q r b : Col ℝ) : Col ℝ :=
  ⟨det b q r / det p q r, det p b r / det p q r, det p q b / det p q r⟩

theorem solve_spec (p q r b : Col ℝ) (hd : det p q r ≠ 0) :
    act p q r (solve p q r b) = b := by
  apply col_ext <;>
    simp only [act, solve, plus3, by3, Col.map, Col.zip] <;>
    field_simp [hd] <;> simp only [det, dot, cross] <;> ring

def correction (R : Row) (t : Pt) :=
  solve (A R t) (U R t) (V R t) (residualVec R t)
def velocity (R : Row) (t : Pt) := minus3 (pred R t) (correction R t)

theorem jac_ne (R : Row) (t : Pt) (h : Verified R) : jacVal R t ≠ 0 :=
  abs_pos.mp (h.positive.trans_le (jac_lower R t))

theorem velocity_ok (R : Row) (t : Pt) (h : Verified R) :
    J R t (velocity R t) = target R t := by
  have eq : J R t (correction R t) = minus3 (J R t (pred R t)) (target R t) :=
    solve_spec _ _ _ _ (jac_ne R t h)
  have linJ (p q : Col ℝ) : J R t (minus3 p q) = minus3 (J R t p) (J R t q) := by
    apply col_ext <;> simp only [J, act, plus3, minus3, by3, Col.map, Col.zip] <;> ring
  rw [velocity, linJ, eq]
  apply col_ext <;> simp only [minus3, Col.zip, sub_sub_cancel]

theorem budget_lt {n d L B E : ℝ} (hL : 0 < L) (hd : L ≤ |d|) (hn : |n| ≤ E)
    (ht : E < L * B) : |n / d| < B := by
  have hb : 0 < B := pos_of_mul_pos_right ((abs_nonneg n).trans_lt (hn.trans_lt ht)) hL.le
  rw [abs_div, div_lt_iff₀ (hL.trans_le hd), mul_comm B]
  exact (hn.trans_lt ht).trans_le (mul_le_mul_of_nonneg_right hd hb.le)

/-- The three simultaneous strict bounds (5). -/
theorem cramer (R : Row) (t : Pt) (h : Verified R) :
    |(correction R t).x| < 1-phase.val ∧
    |(correction R t).m| < R.h.val*k₁.val*r.val ∧
    |(correction R t).y| < R.h.val*k₂.val*w.val := by
  have he := residual R t h
  have ha : Bnd (A R t) (speed R) :=
    combine_bound (tangent R) (Col.map pd R.U) (Col.map pd R.V) t
  have hc := values_bound (area R) t
  rw [area_eq] at hc
  have hd := jac_lower R t
  refine ⟨budget_lt h.positive hd (dot_bound he hc) h.phaseTest,
    budget_lt h.positive hd (det_bound ha he (values_bound R.V t)) ?_,
    budget_lt h.positive hd (det_bound ha (values_bound R.U t) he) ?_⟩
  · simpa only [mul_assoc] using h.uTest
  · simpa only [mul_assoc] using h.vTest

theorem face_pair {c e u r : ℝ} (hb : |e| < c*r) :
    (u = r → -c*u-e < 0) ∧ (u = -r → 0 < -c*u-e) := by
  rw [abs_lt] at hb
  constructor <;> intro hu <;> rw [hu] <;> linarith

theorem inward (R : Row) (t : Pt) (h : Verified R) :
    0 < (velocity R t).x ∧
    (t.u = r.val → (velocity R t).m < 0) ∧ (t.u = -r.val → 0 < (velocity R t).m) ∧
    (t.v = w.val → (velocity R t).y < 0) ∧ (t.v = -w.val → 0 < (velocity R t).y) := by
  obtain ⟨hs,hu,hv⟩ := cramer R t h
  refine ⟨?_, (face_pair (u:=t.u) hu).1, (face_pair (u:=t.u) hu).2, face_pair (u:=t.v) hv⟩
  change 0 < 1 - tilt t - (correction R t).x
  linarith [(abs_le.mp (tilt_bound t)).2, (abs_lt.mp hs).2]

end
end Tube


namespace Tube
noncomputable section
open Bio.prion_general_incidence_global_stability
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def state (x : Col ℝ) : State := (x.x, x.m, x.y)
def Pt.param (t : Pt) : State := (t.s,t.u,t.v)
def coord (c b d : Poly) (p : State) :=
  ev c p.1 + (p.2.1 * ev b p.1 + p.2.2 * ev d p.1)
def chart (R : Row) (p : State) : State :=
  (coord R.C.x R.U.x R.V.x p, coord R.C.m R.U.m R.V.m p, coord R.C.y R.U.y R.V.y p)

theorem coord_smooth (c b d : Poly) : ContDiff ℝ 2 (coord c b d) :=
  ((ev_smooth c).comp contDiff_fst).add
    (((contDiff_fst.comp contDiff_snd).mul ((ev_smooth b).comp contDiff_fst)).add
      ((contDiff_snd.comp contDiff_snd).mul ((ev_smooth d).comp contDiff_fst)))

theorem chart_smooth (R : Row) : ContDiff ℝ 2 (chart R) :=
  (coord_smooth R.C.x R.U.x R.V.x).prodMk
    ((coord_smooth R.C.m R.U.m R.V.m).prodMk (coord_smooth R.C.y R.U.y R.V.y))

theorem coord_deriv (c b d : Poly) (p v : State) :
    fderiv ℝ (coord c b d) p v =
      v.1 * coord (pd c) (pd b) (pd d) p + (v.2.1 * ev b p.1 + v.2.2 * ev d p.1) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) p
  have hc := (ev_deriv c p.1).comp_hasFDerivAt p h.fst
  have hb := (ev_deriv b p.1).comp_hasFDerivAt p h.fst
  have hd := (ev_deriv d p.1).comp_hasFDerivAt p h.fst
  have e := (hc.add ((h.snd.fst.mul hb).add (h.snd.snd.mul hd))).fderiv
  refine (congrArg (fun L : State →L[ℝ] ℝ => L v) e).trans ?_
  change ev (pd c) p.1 * v.1 +
    ((p.2.1 * (ev (pd b) p.1 * v.1) + ev b p.1 * v.2.1) +
     (p.2.2 * (ev (pd d) p.1 * v.1) + ev d p.1 * v.2.2)) = _
  unfold coord
  ring

theorem chart_deriv (R : Row) (t : Pt) (v : Col ℝ) :
    fderiv ℝ (chart R) t.param (state v) = state (J R t v) := by
  have h (c b d : Poly) := ((coord_smooth c b d).differentiable (by decide)
    t.param).hasFDerivAt
  have e := ((h R.C.x R.U.x R.V.x).prodMk
    ((h R.C.m R.U.m R.V.m).prodMk (h R.C.y R.U.y R.V.y))).fderiv
  refine (congrArg (fun L : State →L[ℝ] State => L (state v)) e).trans ?_
  exact Prod.ext (coord_deriv _ _ _ _ _) (Prod.ext (coord_deriv _ _ _ _ _) (coord_deriv _ _ _ _ _))

theorem state_field (z : Col ℝ) : state (field3 z) = F₀ (state z) := by
  have ha : a.val = 1/128 := by norm_num [Fr.val, a]
  have hg : g.val = 1/640 := by norm_num [Fr.val, g]
  simp only [state, field3, F₀, eX, kY, wXY, scale, ai, val_whole, Int.cast_ofNat, d1,
    val_sub, val_mul, Int.cast_one, ha, hg, Bio.prion_general_incidence_global_stability.d,
    Bio.prion_general_incidence_global_stability.a, Bio.prion_general_incidence_global_stability.g, sq]
  congr 2
  ring

theorem chart_regular (R : Row) (t : Pt) (h : Verified R) :
    (fderiv ℝ (chart R) t.param).det ≠ 0 := by
  apply chart_det_ne_zero_of_solve
  intro b
  let c : Col ℝ := ⟨b.1, b.2.1, b.2.2⟩
  refine ⟨state (solve (A R t) (U R t) (V R t) c), ?_⟩
  rw [chart_deriv, J, solve_spec _ _ _ _ (jac_ne R t h)]
  rfl

theorem chart_ok (R : Row) (hc : check R = true) :
    GoodChart F₀ (chart R) r.val w.val := by
  have h := verify R hc
  refine ⟨chart_smooth R, ?_⟩
  intro p hp
  let t : Pt := ⟨p.1, p.2.1, p.2.2, hp.1, hp.2.1, hp.2.2⟩
  have hi := inv_pos.mpr h.hpos
  obtain ⟨hx,hu,hl,hv,hk⟩ := inward R t h
  refine ⟨chart_regular R t h, R.h.val⁻¹ • state (velocity R t), ?_, mul_pos hi hx,
      fun a => mul_neg_of_pos_of_neg hi (hu a), fun a => mul_pos hi (hl a),
      fun a => mul_neg_of_pos_of_neg hi (hv a), fun a => mul_pos hi (hk a)⟩
  change fderiv ℝ (chart R) t.param _ = F₀ (state (point R t))
  rw [map_smul, chart_deriv, velocity_ok R t h, ← state_field]
  change R.h.val⁻¹ • R.h.val • state (field3 (point R t)) = _
  rw [inv_smul_smul₀ h.hpos.ne']

theorem raw_end (p : List Int) (s : Int) : (atEnd s p : ℝ) = raw p s := by
  induction p with
  | nil => simp [atEnd, raw]
  | cons z p ih => rw [atEnd, raw, Int.cast_add, Int.cast_mul, ih]

theorem connect_ok {p q : Poly} (h : connect p q = true) :
    ev p 1 = ev q (-1) := by
  rw [connect, decide_eq_true_eq] at h
  have e := congrArg (Int.cast : Int → ℝ) h
  simp only [Int.cast_mul, raw_end, Int.cast_one, Int.cast_neg] at e
  exact (div_eq_div_iff p.dp.ne' q.dp.ne').mpr e

theorem seam {P R : Row} (h : joined P R = true) (u v : ℝ) :
    chart P (1,u,v) = chart R (-1,u,v) := by
  simp only [joined, link, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,⟨⟨d,e⟩,f⟩⟩,⟨⟨i,j⟩,k⟩⟩ := h
  simp only [chart, coord, connect_ok a, connect_ok b, connect_ok c, connect_ok d, connect_ok e,
    connect_ok f, connect_ok i, connect_ok j, connect_ok k]

theorem safe (R : Row) (hc : check R = true) (p : State) (hp : p ∈ box r.val w.val) :
    0 < 1 + (1/128) * (chart R p).2.1 - (1/128)^2 * Real.exp (chart R p).1 ∧
    (chart R p).2.2 ≤ -8 := by
  let t : Pt := ⟨p.1,p.2.1,p.2.2,hp.1,hp.2.1,hp.2.2⟩
  obtain ⟨hx,hm,hy⟩ := range_ok R t (verify R hc)
  refine ⟨?_, hy.2.le⟩
  have e : Real.exp (point R t).x ≤ 81 := by
    refine (Real.exp_le_exp.mpr hx.2.le).trans ?_
    have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4
    rw [← Real.exp_nat_mul] at he
    norm_num at he
    exact he
  change 0 < 1 + (1/128) * (point R t).m - (1/128)^2 * Real.exp (point R t).x
  linarith [hm.1]

end
end Tube

namespace Tube

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def row00 : Row :=
  ⟨grid 35216321151677,
   ⟨dataP [-249476653530990, -253234071274051, -3626888675147, 76071505284, -42271894515, 10787345147, -1262062653, 126711136, -9620464, 87102, 125969, -28221, 4197],
    dataP [-1671871508769455, 22336261601099, 6518078546886, -1897759876473, 397801280089, -63279093625, 7613853298, -603510932, -1344056, 11782999, -2787606, 442413, -52855],
    dataP [-2847940116978076, 65491778044697, -4045627615701, 5929358887, 439404255, -217479894, 46882762, -4818198, 424812, -28979, 333, 291, -61]⟩,
   ⟨dataP [-11700101305726, -858366731401, 373426294178, 2994429897, -231884895, -115164535, -15112997, 5305791],
    dataP [-19128488820740, 658975765924, -194852778787, 43462953979, -4627377408, -334549954, 245803688, -56905172],
    dataP [-23450154229008, 649274739420, -49436834882, 3526325228, 1945077, -2932698, -95446, -93509]⟩,
   ⟨dataP [-15607161522024, -962992286891, 882849773127, 24791422983, -2746732868, 9409762, -68125404, 13943403],
    dataP [-35013499865063, 625793392301, -193963412450, 33832644227, 1295849733, -2221483289, 638274648, -113028327],
    dataP [-58307048823549, 1325487210795, -102350488928, 7830922886, 144141294, -18888405, 1083574, -352251]⟩,
   dataP [116015572920197, -104375515738715, 45456768405685, -12704041481626, 2525913761627, -364661289246, 33708525293, 90662027, -847647464, 222727739, -38877636, 5066347, -440972],
   dataP [372164309647057, 86592785790032, 4724823358975, -455442689226, -58498150145, -223461159, 277951985, 12606521, -604660, -64616, -1693, 236, 12],
   dataP [285564499359755, -505244666069, 1110746182, 109751404, -67900810, 17565086, -2106049, 212213, -16286, 208, 200, -46, 7]⟩

def row01 : Row :=
  ⟨grid 43260088720178,
   ⟨dataP [-831529774495019, -330606022966246, -5334075669716, 71379408848, 42326051175, 6175317292, -1013920532, 87367877, -12475577, 1541037, -122844, 6133, 248],
    dataP [-1603621004852801, 42930948585395, 1298307574293, -504676876397, 139683867920, -29911926635, 5156296727, -733731113, 86684238, -8135688, 462392, 29957, -15468],
    dataP [-2722018250526760, 58416085231018, -6041983318420, 11679008105, 449390103, 259377030, 30160969, -4688586, 366388, -45008, 5018, -371, 18]⟩,
   ⟨dataP [-11738251148390, 1012476442358, 561615231504, -9980120112, -3505133699, -200191263, 33692214, 680334],
    dataP [-18260369927887, 293550080019, -47695095373, 18526322375, -4680929064, 783468050, -72638436, -2552734],
    dataP [-22209916799033, 591016389253, -39569005868, 6189236351, -117866456, -18921937, -684720, 116074]⟩,
   ⟨dataP [-13167327795881, 3939564388330, 1439609048527, -11622713238, -10083270855, -391321332, 54218769, 5964712],
    dataP [-34243552679719, 229786191387, -47726678874, 21092577280, -5345041820, 752207384, -6967085, -24715329],
    dataP [-55772337500181, 1216358388095, -71918347928, 15263276098, -132835270, -56499922, -1200246, 146688]⟩,
   dataP [14670759259856, -17231518870610, 9841610270607, -3631732674186, 972088900429, -201077549071, 33380285274, -4506682219, 475770955, -30024139, -2147866, 1207546, -274737],
   dataP [582133490619585, 120813437845383, 40796527746, -1701899247898, -84050021985, 11815884879, 1129980058, -40585970, -8980021, -107894, 49448, 2857, -181],
   dataP [284444418838994, -614259573659, 1781023423, 91374689, 65924058, 9198965, -1668331, 148995, -20591, 2551, -208, 11, 0]⟩

def row02 : Row :=
  ⟨grid 50940542221699,
   ⟨dataP [-1574832263029280, -412879735708367, -4582575477940, 928914554702, 108826785276, -5530938205, -1200563953, 71365289, 2351485, 593579, -145406, 9968, -540],
    dataP [-1507100291976315, 52882089868858, 101464961414, -66910598640, 23633247064, -6483601126, 1431202703, -260428158, 39857887, -5238352, 604772, -62291, 5586],
    dataP [-2623318335917631, 38061061921303, -8208636227658, 50853670872, 7904926898, 719192960, -39334038, -5935038, 366539, 7125, 2090, -493, 33]⟩,
   ⟨dataP [-7058525026081, 3720132990279, 537505922912, -70058365587, -6271572116, 522332253, 72532151, -4553025],
    dataP [-17730456541550, 263329083412, -2689573247, 2234561096, -915698024, 268748037, -58001723, 9065961],
    dataP [-21050293727557, 588332818923, -6305653481, 6893565963, -629569399, -35006197, 3101691, 308901]⟩,
   ⟨dataP [1878350795357, 11307369757474, 1468201676995, -169609312483, -17893074919, 1290692893, 191499675, -8759808],
    dataP [-33839021493683, 205090460658, 2016354078, 1550592779, -957641678, 333378974, -76460779, 11432303],
    dataP [-53312919397703, 1304986680687, 24943143526, 18533615003, -1443148875, -108527346, 7436435, 837705]⟩,
   dataP [1046148608062, -1534536269817, 1108430360123, -521856726215, 178953893797, -47401410748, 10062511140, -1759969704, 260207921, -33378163, 3781599, -369935, 26537],
   dataP [826625973343609, 111776409842398, -16549632716103, -2769754173563, 186047122656, 40170523995, -1340822408, -451678233, 3800735, 4348771, 65139, -37459, -1464],
   dataP [283118013016232, -708707884672, 6585819467, 1364973149, 155232156, -10187932, -1793444, 126583, 2768, 902, -234, 17, -1]⟩

def row03 : Row :=
  ⟨grid 73863786221464,
   ⟨dataP [-2597018850021786, -599888822239289, 10203478977047, 4314859536943, -100986635538, -76483872450, 3663205186, 1167582050, -89844854, -14012760, 1344386, 205098, -28241],
    dataP [-1377424586713202, 76680420515841, -70857808452, -5541302929, 3046821118, -1323386272, 473389685, -142150811, 36226579, -7876409, 1463065, -232291, 31738],
    dataP [-2578256057232296, -984683442253, -15714618940106, 470790741965, 49287235123, -1690262923, -644831618, 34286782, 7245697, -592982, -67022, 7043, 816]⟩,
   ⟨dataP [4084774661834, 7028574806555, -206331878503, -263593483387, 15105117592, 4853194966, -417320971, -78198968],
    dataP [-17086658201260, 383567077014, 2050260131, 14391644, -37159637, 30385020, -15535794, 5865800],
    dataP [-19570320483182, 928346780515, 39192167744, -607970251, -3028138001, 177223978, 35137866, -3188659]⟩,
   ⟨dataP [35404195909243, 21328858882327, -323747933858, -697090435555, 33391997582, 13408988081, -991849975, -222587045],
    dataP [-33318338981026, 318599736245, 5406595306, -355721399, 126021191, -12678990, -9267111, 6409852],
    dataP [-49753013018468, 2409175249775, 207062847688, 2591081873, -8030266620, 360221617, 100325930, -7304167]⟩,
   dataP [27697286202, -59029376583, 63906712013, -46401996331, 25193075968, -10814083899, 3788421815, -1103354609, 269867297, -55695340, 9726363, -1449597, 190486],
   dataP [970145147953702, -3393857154975, -54156822596996, 1812120506866, 1675808819390, -102290724841, -38138997501, 3390439453, 724260797, -87180120, -12208268, 1949203, 186158],
   dataP [281445661373610, -935690255515, 42048201549, 5869386436, -251606888, -115184975, 7145342, 1725712, -158885, -19953, 2307, 291, -47]⟩

def row04 : Row :=
  ⟨grid 84406887383306,
   ⟨dataP [-3798162609617743, -579562277795792, 38633859143752, 1822152556095, -756237180882, 31533276151, 12723135054, -1731116619, -94284665, 39299631, -1415845, -571115, 64472],
    dataP [-1213466860907494, 87249634690695, -102082684559, -7879137, 50391653, -24084789, 9852532, -3522040, 1114402, -314591, 79564, -18042, 3658],
    dataP [-2646975323275009, -68821979651079, -15218186964986, 1084111016898, 8710616946, -9043473907, 426545236, 101746115, -13839563, -462129, 234188, -9964, -2652]⟩,
   ⟨dataP [16090294950629, 3966563075344, -1546548853690, -35648870558, 46584780563, -4286322460, -657003727, 159092331],
    dataP [-16255414455254, 448277025965, 2655531868, 9965857, 2071629, -715308, 185185, -26004],
    dataP [-17460373576639, 1136276322545, -30442819242, -21559036708, -157637752, 477429711, -43921615, -4200806]⟩,
   ⟨dataP [73941194344255, 14503978456312, -3938882940904, -126183402320, 125053453147, -10593875739, -1937828049, 422879396],
    dataP [-32612469729765, 388566105532, 6519561486, 78164191, 10957012, -3950212, 1298990, -345856],
    dataP [-43759824909258, 3513860444146, 78960088423, -55633366387, -1293755162, 1285487594, -103041768, -13320746]⟩,
   dataP [388296744, -799510308, 876399076, -672151607, 401213291, -196957623, 82143643, -29704210, 9433567, -2650967, 661240, -146230, 28493],
   dataP [759990414652455, -185821295603930, -18372437826578, 11122239038724, -696453491129, -277951418341, 51044882231, 2012723798, -1504052701, 103765382, 24959689, -4807965, -94161],
   dataP [279681981631247, -792948255309, 84731900855, 907738685, -1178032389, 66675807, 18555293, -2884458, -108357, 61012, -2856, -829, 107]⟩

def row05 : Row :=
  ⟨grid 106131887974092,
   ⟨dataP [-4905261271098804, -509414002283259, 54232527113541, -3994748708955, -196536693030, 146750733257, -20308413338, -313973817, 551013487, -81516812, 8852, 1893830, -293970],
    dataP [-1017030595066455, 109127804652668, -160729110834, 156073677, 853170, -462659, 196084, -75146, 26375, -8554, 2579, -727, 192],
    dataP [-2867637303190342, -152793992240036, -13295340493139, 1687134917358, -108410918740, -955729742, 1810823206, -238062967, 240432, 4456091, -644451, 7458, 11290]⟩,
   ⟨dataP [17668437149335, -2606098581640, -1490120516911, 268276291619, -8201973936, -6771442317, 1638695624, -113761982],
    dataP [-15229805489705, 578979367052, 4343476734, 29300885, 214732, -32495, 13063, -4556],
    dataP [-15280994903538, 888941312085, -229415545849, -19034315953, 4381680459, -189747232, -65468545, 15954133]⟩,
   ⟨dataP [87647308533571, -1447069193836, -3918026501055, 687185700985, -19789353234, -18933340623, 4467307306, -274266036],
    dataP [-31701048610684, 527401396239, 11363212838, 214630325, 3307903, -103456, 54989, -19440],
    dataP [-36039334961123, 3879003978330, -373789278274, -58436681413, 10772071901, -389059202, -189162053, 42805894]⟩,
   dataP [7603170, -13760233, 13916572, -10270800, 6128857, -3116818, 1393636, -559049, 203977, -68348, 21176, -6095, 1635],
   dataP [347011175841769, -188369223892611, 34735631718348, 1726422396358, -2035103782034, 370109527895, -2421811298, -11831270134, 2358847691, -92535362, -51122862, 12080666, -796765],
   dataP [278309127608615, -550951528197, 104870901366, -8984976561, -99012275, 225118525, -34528190, 39853, 830961, -133528, 1700, 2807, -471]⟩

def row06 : Row :=
  ⟨grid 136176980628753,
   ⟨dataP [-5832086536283316, -411358535848247, 50787681585778, -4629768277881, 764817279290, -53691387154, -10494469215, 4170530323, -690602508, 46141279, 7903435, -3036459, 489379],
    dataP [-768717708558752, 139082480124862, -262842872558, 331096287, -285516, -11421, 4515, -1620, 545, -173, 52, -15, 4],
    dataP [-3268524081704070, -246292580592387, -7873015998616, 1867665591038, -156233802199, 17868520620, -1184950104, -120241848, 50582054, -7875982, 534650, 59750, -24106]⟩,
   ⟨dataP [6687233400908, -7771416218477, -383319282740, 202545408453, -40282160844, 5421959324, -176357691, -141409459],
    dataP [-13884948370128, 768930008426, 7489799129, 64979221, 404990, 1129, 365, -130],
    dataP [-14571657387659, -366400910254, -422534100056, 12614909278, 3290127174, -664887131, 84928227, -4509767]⟩,
   ⟨dataP [70900822022278, -13870301972349, -1231401793641, 483348563324, -106180362801, 15243491417, -497004684, -416108318],
    dataP [-30435069909639, 747783285700, 21294344425, 516424140, 9269168, 129036, 3110, -526],
    dataP [-29573935013266, 2157576495829, -853336672038, 7371652098, 7993043845, -1670342698, 225256535, -10904213]⟩,
   dataP [282471, -412814, 352619, -226080, 120273, -55903, 23403, -8998, 3219, -1081, 344, -104, 30],
   dataP [83522916624086, -73083138382869, 29637945844588, -6727487423877, 647099436333, 117773267209, -60712961944, 12193857387, -1113880926, -112990316, 64245786, -12877235, 1323359],
   dataP [277497776526748, -254271246026, 90478729577, -10091625259, 1442728874, -114809397, -13591889, 6534503, -1144652, 86337, 10613, -4671, 788]⟩

def row07 : Row :=
  ⟨grid 185500784732596,
   ⟨dataP [-6562223905715411, -297391849686647, 65817359394246, -1767252384233, 517626955664, -122774862915, 21698679984, -2456495974, 229350, 80876182, -23378064, 4197389, -497263],
    dataP [-441638871548246, 187774642410840, -483395864873, 829613372, -1066289, 491, 216, -72, 23, -7, 2, -1, 0],
    dataP [-3873402294824277, -351771658020465, 3530704493880, 2696402193289, -144294887994, 17435310653, -3063475175, 463851635, -48336999, 879788, 1011064, -284823, 48378]⟩,
   ⟨dataP [-12053638488148, -10385261301388, 470259778702, 77206969122, -19103977471, 4605204063, -938968836, 162132976],
    dataP [-12025916719852, 1097151857148, 14778111098, 174173437, 1472262, 9994, 69, -4],
    dataP [-17562671369578, -2793821456711, -519157191243, 57661214821, -38348271, -341164934, 79039814, -14632266]⟩,
   ⟨dataP [35281701675064, -20791658035374, 316688346647, 146371785063, -38801766175, 11166611163, -2600180286, 490879172],
    dataP [-28542725334408, 1168145843176, 46914108737, 1546436234, 37777079, 738542, 12103, 145],
    dataP [-28982704970122, -2054221618896, -1246574725029, 82463901356, 907826098, -612248699, 176612599, -38806307]⟩,
   dataP [21107, -22301, 16716, -9496, 4606, -1967, 765, -276, 94, -30, 9, -3, 1],
   dataP [9739228869663, -12171542661823, 7727820909452, -3227751672641, 964492001668, -207256283280, 28366749045, -430457656, -1042813290, 349810750, -70888961, 9621300, -580863],
   dataP [277304891620535, 83709632838, 95893682680, -6842188076, 1033436426, -217896215, 38491178, -4584096, 93865, 119857, -37141, 6882, -847]⟩

def row08 : Row :=
  ⟨grid 225769062143420,
   ⟨dataP [-6909384874566027, -22785058232368, 90983705616400, -367644408342, 68310411455, -21410583888, 5681781492, -1282447180, 245007028, -38579637, 4592222, -267165, -48842],
    dataP [-27694790293701, 225942607395288, -707917759905, 1478686347, -2316458, 2850, 1, -4, 0, 0, 0, 0, 0],
    dataP [-4609387206594976, -366616949511810, 27228637857672, 3383238842793, -143692909545, 6849838248, -769967566, 147321246, -28349417, 4815476, -689720, 76821, -4720]⟩,
   ⟨dataP [-32219883042881, -9300928710425, 1048316872662, 31968718290, -2961512027, 893941015, -205428811, 41591043],
    dataP [-9518869524830, 1418279084215, 23672513223, 338454875, 3483513, 28863, 200, 1],
    dataP [-25692901351019, -5198757602308, -231321768680, 90483852319, -2347354389, 26365597, 15572213, -3609115]⟩,
   ⟨dataP [-8215105078055, -22047672385757, 1177614944403, 83159950295, -1756528614, 1460717151, -358938666, 86802105],
    dataP [-25704443892972, 1704780009907, 86505342990, 3462409589, 102953564, 2450250, 48598, 826],
    dataP [-38762879565050, -7746502851015, -1039032718659, 144103656476, -988182292, 126899252, 19251905, -4889809]⟩,
   dataP [6149, -498, 2008, -169, 330, -29, 37, -3, 3, 0, 0, 0, 0],
   dataP [712780528291, -928385983034, 673555651827, -343736617881, 135773290864, -43415105092, 11486810101, -2523342500, 451171287, -60832560, 4260320, 646943, -330802],
   dataP [277904074700430, 530421726498, 98859704121, -5598358725, 333592067, -44997571, 10044511, -2209019, 422131, -67180, 8231, -552, -64]⟩

def row09 : Row :=
  ⟨grid 291089351576600,
   ⟨dataP [-6488053723169286, 502392549489918, 148518002727028, -415824921529, 6924215774, -2216568691, 682369496, -195856112, 49578442, -11685355, 2453363, -477059, 81503],
    dataP [485868404614890, 287163849434515, -1160049009004, 3124128211, -6323641, 2265, -4247, -2071, -938, -397, -158, -60, -21],
    dataP [-5268987101840936, -251290064086066, 77416953148520, 4976881687902, -261573892958, 10707030440, -476487093, 37765867, -6206021, 1275058, -264516, 50335, -8958]⟩,
   ⟨dataP [-47680019522268, -5243946983408, 2048148456135, 55193586458, 577625509, 167719978, -39592266, 10215216],
    dataP [-6143743806177, 1975449750792, 43404259273, 797135472, 10586303, 114461, 1759, 373],
    dataP [-37782656706543, -6370333441451, 536691289114, 154463030143, -4461278499, 244184856, -5969964, -544058]⟩,
   ⟨dataP [-51508941989330, -19743054437724, 2972187436585, 218907109262, 10726827760, 639842745, -36284234, 13993636],
    dataP [-21303743829319, 2785704218818, 189238680634, 9743729434, 373598265, 11465839, 294237, 6974],
    dataP [-60231138698354, -13233490217360, -101364471977, 308318456415, 2854655731, 685044662, 3417925, 18800]⟩,
   dataP [27470, 49031, 58251, 51863, 38456, 24623, 14051, 7271, 3462, 1532, 636, 249, 92],
   dataP [68429497947, -61091231361, 46090821678, -23707806657, 10756044274, -3991765710, 1339863201, -389120970, 103456945, -24239623, 5202669, -975636, 163979],
   dataP [279576615634153, 1169686760615, 112792981047, -7904199457, 404429238, -21597620, 1997105, -375065, 86691, -19983, 4183, -812, 139]⟩

def row10 : Row :=
  ⟨grid 206085808603874,
   ⟨dataP [-5198753922198259, 712346615937471, 73405049416951, -141635773419, 5275924, -95528432, -13533518, -4465296, -708716, -180954, -31120, -6894, -1294],
    dataP [972970297539981, 200520387112623, -573493822326, 1091202211, -3209141, -1007670, -539932, -257671, -111558, -44371, -16372, -5648, -1834],
    dataP [-5449628603164409, 36761867498329, 49532807549537, 1228770181678, -46897963501, 1276179881, -33748626, 549193, -100019, -9923, -2559, -390, -81]⟩,
   ⟨dataP [-50380028474164, 1594334773257, 1176151178053, 22016407436, 335344288, 17190210, 2467592, 639512],
    dataP [-2639030115760, 1508644057164, 23899292569, 310122609, 3183666, 183761, 84182, 38867],
    dataP [-46362392102803, -2311066761844, 632262904613, 46296934724, -666980938, 32542415, -471487, 70492]⟩,
   ⟨dataP [-75368402291269, -5263680980835, 2161254198407, 110011987388, 4052229247, 137215507, 7987492, 1403117],
    dataP [-15941864067760, 2495896389139, 123462836883, 4493842795, 122426891, 2923009, 193230, 69419],
    dataP [-81558841267653, -7642708130343, 783477829318, 123589507043, 2246327648, 134930772, 1808645, 184644]⟩,
   dataP [2680142, 6782807, 9281787, 9007900, 6906942, 4432822, 2467883, 1221033, 546327, 223972, 84992, 30098, 10013],
   dataP [36018635435, 4704191892, 6645605228, 998436176, 626733916, 103594097, 40472929, 7062339, 2015465, 358155, 82353, 14486, 2863],
   dataP [281867241476940, 1057072259872, 39334501830, -2001684892, 68086911, -2160673, 41021, -8538, -953, -273, -46, -10, -2]⟩

def row11 : Row :=
  ⟨grid 122765497863001,
   ⟨dataP [-3875730180738718, 563250121840715, 25805505925231, -31072081924, -338266020, -72378758, -13418546, -2462796, -454649, -86701, -17049, -3412, -681],
    dataP [1291484966272749, 118364728485795, -201788214048, 139468684, -48932028, -21965825, -8514855, -2912163, -895075, -250689, -64675, -15503, -3477],
    dataP [-5260143012144450, 121227738072708, 19427564887451, 202770140648, -4785202260, 70419688, -2059527, -143232, -25910, -4245, -735, -132, -24]⟩,
   ⟨dataP [-44749287975671, 3289672641959, 457000872942, 5298366215, 97041330, 10963953, 1881787, 322077],
    dataP [-169544965571, 945592791334, 9041918988, 82143751, 6938603, 2807729, 1029968, 332116],
    dataP [-48256142074539, 30134932053, 299856321954, 9059284202, -51209214, 2781757, 116820, 21837]⟩,
   ⟨dataP [-77789681482987, 1516152154735, 978227031632, 29725311232, 743733787, 33664357, 4316849, 719903],
    dataP [-11625700476685, 1743238047169, 52179434883, 1152556920, 30513417, 5608627, 2020922, 666215],
    dataP [-91241229168266, -2476459245686, 502178318892, 29927453025, 432966705, 13079431, 410413, 50900]⟩,
   dataP [294769732, 589853809, 617192686, 447700342, 252212321, 117315189, 46808141, 16441479, 5180292, 1484916, 391534, 95804, 21912],
   dataP [70613723301, 30412443950, 11422928687, 3090162588, 742163131, 153783373, 29103016, 5024176, 808293, 121647, 17298, 2334, 300],
   dataP [283646455015883, 695988168173, 10896292425, -342857602, 6306924, -221346, -17959, -3713, -684, -132, -26, -5, -1]⟩

def row12 : Row :=
  ⟨grid 87421965011849,
   ⟨dataP [-2835903254297955, 463814563798276, 12998485598624, -13836896133, -668463059, -134374378, -27046572, -5533219, -1126872, -222923, -42111, -7533, -1273],
    dataP [1493545841109894, 83794273861098, -104694272731, -1637967044, -755294368, -272694779, -84167270, -22799945, -5524898, -1214946, -245183, -45814, -7984],
    dataP [-4994662743549418, 134902443106034, 10338678437703, 62029277844, -1113151965, 4153210, -1455594, -231909, -42045, -7648, -1366, -235, -39]⟩,
   ⟨dataP [-37749759995204, 3492024812804, 246892132913, 2401498014, 102255082, 16330520, 2871556, 508417],
    dataP [1476480088692, 696259757486, 5123548846, 219101765, 78881983, 26263640, 7424832, 1824544],
    dataP [-47280506704665, 808723732649, 175277961940, 3182310682, -3830147, 1336831, 151109, 23205]⟩,
   ⟨dataP [-72170166838429, 3663181969941, 581430814910, 13228830760, 385351231, 38376364, 6447784, 1148923],
    dataP [-8481904526866, 1376732427000, 30264388785, 843134505, 167710734, 55742213, 16217518, 4114985],
    dataP [-93855027649178, -344953091462, 336833589443, 12040046204, 149131378, 4562785, 364102, 52804]⟩,
   dataP [11853776949, 19532657748, 16640366296, 9740761818, 4396184579, 1628204268, 514556368, 142496186, 35251474, 7904205, 1624602, 308842, 54696],
   dataP [181344745024, 86913051505, 27488256997, 6559625447, 1304432120, 224772238, 34575617, 4834269, 622968, 74732, 8410, 893, 90],
   dataP [284868329966680, 520120871525, 4680877094, -112001466, 522352, -219685, -40834, -8461, -1731, -344, -65, -12, -2]⟩

def row13 : Row :=
  ⟨grid 63762193661998,
   ⟨dataP [-1995006611793639, 370971018192796, 6862850101765, -11204949013, -1589918957, -346376007, -71947030, -13951306, -2497746, -412025, -62781, -8872, -1167],
    dataP [1638119856354347, 60809861549762, -88905792426, -15798911776, -5500557353, -1565257508, -379344691, -80411150, -15196566, -2597142, -405695, -58377, -7777],
    dataP [-4730137032445733, 124862669841767, 5660355493011, 21015486159, -350753714, -11757521, -2580159, -458877, -78138, -12463, -1854, -257, -33]⟩,
   ⟨dataP [-30958711641451, 3187862016703, 139740466143, 1623870932, 161821065, 28423188, 4845925, 766757],
    dataP [2698462452115, 525148741705, 5914757147, 1365970493, 422200627, 106095427, 22270537, 3981013],
    dataP [-45341278331387, 1052843370146, 102042221585, 1250783213, 6436675, 1355586, 191137, 27461]⟩,
   ⟨dataP [-64023613801269, 4232844588748, 351336254813, 7131086847, 415803107, 66141476, 11583714, 1921810],
    dataP [-6003066348591, 1092406521894, 24064284600, 3167987565, 962361700, 251439897, 55357614, 10497093],
    dataP [-93380522761050, 679343278845, 214003003561, 5150216266, 63345244, 3469900, 449548, 66216]⟩,
   dataP [235123651161, 309882112050, 209937879300, 97257093240, 34593834773, 10060430233, 2487912131, 537336797, 103309585, 17930590, 2838083, 412469, 55216],
   dataP [464138964832, 205892655197, 55000785627, 10927742857, 1775863683, 247695445, 30567817, 3405320, 347245, 32708, 2858, 231, 17],
   dataP [285781226213110, 390427388048, 2174339062, -48387016, -2027460, -533905, -110780, -21558, -3868, -639, -98, -14, -2]⟩

def row14 : Row :=
  ⟨grid 49037318920639,
   ⟨dataP [-1317343465521606, 303844995800516, 3983717541038, -22806597365, -4893686928, -1018330464, -187971890, -30906406, -4559997, -607956, -73544, -8060, -790],
    dataP [1745231746092377, 46207030912794, -276984953809, -90371784701, -25540826674, -5890512384, -1152588849, -196300021, -29599958, -3991901, -482746, -51884, -4790],
    dataP [-4491419550243129, 111574752679199, 3409189348541, 8004289357, -267397525, -33036283, -5853357, -928028, -133763, -17568, -2111, -232, -23]⟩,
   ⟨dataP [-24870571963401, 2848030842175, 91138544555, 2097454187, 316898152, 50856481, 7045105, 802306],
    dataP [3660504857446, 443723868871, 19166709687, 5623363868, 1339877383, 250843325, 37400089, 4299477],
    dataP [-43152359275244, 1096581833416, 64421261209, 625202121, 12809542, 1924710, 246641, 27485]⟩,
   ⟨dataP [-55390698131569, 4273781207517, 238603041301, 6603644903, 787637666, 131386327, 19880126, 2609531],
    dataP [-3961406984656, 961306564310, 51448721510, 13732729125, 3445134083, 694966459, 115374393, 15883664],
    dataP [-91479764376218, 1143221957490, 143618367671, 2635120906, 48418880, 4832115, 649500, 80792]⟩,
   dataP [2611433753399, 2818975551957, 1558465434299, 587160843553, 169268034559, 39743713404, 7896842894, 1360850419, 206465998, 27742553, 3279957, 330392, 25265],
   dataP [1083854410095, 429632463816, 98279190499, 16485656887, 2237006364, 258438807, 26212940, 2377555, 194375, 14224, 894, 41, 0],
   dataP [286478420644267, 305762501908, 1076829983, -47964562, -7407374, -1574923, -291314, -47988, -7091, -946, -115, -13, -1]⟩

def row15 : Row :=
  ⟨grid 39107261839210,
   ⟨dataP [-758522182073993, 253403316707942, 2327150014067, -66575476225, -14134838899, -2563826533, -398730204, -53866499, -6351666, -647221, -54486, -3165, 28],
    dataP [1826436928544481, 34483033164342, -1207850279613, -363690797608, -84975523463, -16091735784, -2556132738, -346347899, -39953316, -3782719, -251422, -202, 3655],
    dataP [-4279806017457525, 98809829180234, 2190271684865, 1919395301, -484249177, -77692823, -11796821, -1574946, -186384, -19549, -1793, -137, -7]⟩,
   ⟨dataP [-19440030056369, 2557610435203, 71884771139, 3649089780, 533594403, 63172380, 4809000, -58750],
    dataP [4572929225079, 491819463719, 62200485295, 14951724911, 2578979370, 305893186, 16920975, -2691243],
    dataP [-40969296825522, 1064399243135, 43378567074, 416337672, 20003172, 2323881, 196044, 6200]⟩,
   ⟨dataP [-46887743455353, 4165935427421, 191808602672, 10220389201, 1509835926, 209135575, 22958657, 1713903],
    dataP [-1933393267516, 1127200428152, 164687598334, 41786717282, 8124303877, 1201559880, 130109770, 7650263],
    dataP [-88944862936314, 1345020870667, 101246561104, 1651431137, 59910998, 6857039, 733370, 59179]⟩,
   dataP [19015062324440, 17118679311140, 7862922615611, 2449440151655, 579801546690, 110519234776, 17470937643, 2303362115, 245362610, 18126790, 17926, -315730, -76685],
   dataP [2298658928955, 806928199330, 159520064122, 22867835466, 2627716199, 254573476, 21323216, 1547219, 93332, 3799, -73, -41, -6],
   dataP [287031108795225, 246320409278, 323786021, -108918411, -21843555, -3980051, -619921, -83844, -9893, -1008, -85, -5, 0]⟩

def row16 : Row :=
  ⟨grid 29750036494689,
   ⟨dataP [-305691063417590, 198164059322646, 861823242646, -138799937387, -23971586383, -3381615413, -394690890, -37703762, -2734927, -97487, 11624, 3201, 464],
    dataP [1880234728505680, 18155871072267, -3542240482563, -838784000413, -149998315186, -21197382523, -2385220833, -201661231, -8927720, 875493, 293783, 47568, 5714],
    dataP [-4099034402840711, 81036451360842, 1264305560146, -2622319395, -736335969, -100703625, -11858367, -1186958, -99149, -6368, -199, 23, 6]⟩,
   ⟨dataP [-14687674005924, 2175518668900, 60797327149, 4263343424, 385330405, 6730149, -5456867, -1304496],
    dataP [5743519391455, 700932170481, 119140682936, 18372035176, 1370407432, -122666247, -60952568, -12011447],
    dataP [-38958187090786, 929303412856, 26680987014, 285800420, 16016847, 800197, -74377, -26431]⟩,
   ⟨dataP [-38883413871906, 3790035873604, 167325100650, 13341644674, 1552178073, 124469906, 1629755, -1559614],
    dataP [892510430775, 1783932245493, 359996976370, 66483666297, 8193101359, 515209218, -43820997, -19533543],
    dataP [-86253032808221, 1307419871653, 64575524951, 1050337506, 55287854, 4521548, 192874, -20429]⟩,
   dataP [95012715352337, 66890867463632, 23837170745861, 5683635428423, 1004010525456, 135578078891, 13375338114, 677361799, -74484767, -27804311, -4953201, -649099, -64735],
   dataP [4369094006743, 1257859146507, 200693117655, 22985729720, 2084903635, 156029197, 9592213, 436934, 5562, -1808, -292, -30, -2],
   dataP [287464920323724, 186906481905, -581499253, -217709974, -37218377, -5259185, -614152, -58630, -4236, -147, 19, 5, 1]⟩

def row17 : Row :=
  ⟨grid 23725654104514,
   ⟨dataP [52157662819433, 158805224646598, -398850866269, -244994513616, -33656993958, -3573765579, -280322017, -11994859, 740493, 237115, 31335, 2747, 131],
    dataP [1894496473967369, -6075910689709, -8052933562074, -1499581694814, -201496569227, -19313389109, -1030916604, 53235578, 22435084, 3401269, 338802, 19458, -641],
    dataP [-3949311692722245, 68211913157464, 780766830037, -6646708205, -1029624839, -112878328, -9985139, -669055, -24554, 1472, 409, 49, 4]⟩,
   ⟨dataP [-10552122510409, 1948827595606, 57265721657, 2973020184, -117422137, -77727430, -13842850, -1574839],
    dataP [7504095331781, 1054356658360, 140821569238, 5343813329, -2738142245, -764618582, -114538890, -10690441],
    dataP [-37199720393463, 820139728036, 18159013230, 203969998, 3830443, -1337469, -303100, -39195]⟩,
   ⟨dataP [-31434260764088, 3639018819327, 175388372745, 13995975922, 816263898, -55555610, -22677424, -3509650],
    dataP [5740434692569, 3132510610723, 564779989436, 63049425991, 1057092530, -1069353875, -244936873, -32120149],
    dataP [-83687535224651, 1237148059929, 45529952476, 810771183, 37694656, 379717, -374135, -70219]⟩,
   dataP [338777921233147, 191134943913836, 53438114327057, 9574310977671, 1147289290782, 73538529676, -4413226499, -2129857794, -363363340, -40223586, -2542075, 91053, 54640],
   dataP [7437074705381, 1802281324888, 239009345122, 22464177423, 1633340890, 92445790, 3529839, -8961, -18016, -2107, -154, -6, 0],
   dataP [287797229520976, 144731471584, -1848159699, -381725023, -52310901, -5552863, -434082, -18206, 1228, 379, 50, 4, 0]⟩

def row18 : Row :=
  ⟨grid 21127586272771,
   ⟨dataP [348767579510372, 136681269654635, -2227773562923, -471819804263, -52527501012, -3773123067, -56428523, 29924725, 5085402, 443204, 10689, -3445, -662],
    dataP [1841019291196093, -52888554299165, -17693101603096, -2670490312661, -246934905834, -6014471668, 2422340118, 498812675, 51438798, 1846881, -397353, -93013, -10295],
    dataP [-3817628247218717, 63275051459905, 563880877660, -14219750341, -1761923103, -156492554, -9295449, -103681, 57986, 8632, 672, 14, -4]⟩,
   ⟨dataP [-6647280940221, 1947074204148, 49780925849, -2399916539, -1286709200, -213224598, -19220288, -266653],
    dataP [9977164098555, 1336893264556, 26613922721, -44202397650, -11465656478, -1439752464, -55098584, 16769222],
    dataP [-35582973255375, 793382163194, 15244738228, 85593859, -23880396, -5195661, -614861, -42276]⟩,
   ⟨dataP [-23825629579585, 3977008359420, 207677256422, 9193825984, -1324112628, -404950712, -52696253, -3291856],
    dataP [14080288266497, 5215521354647, 639710624705, -12331799526, -19769240469, -3801370884, -352200948, 3865196],
    dataP [-81180045640520, 1263567743409, 40317147733, 715944999, -2945632, -7434056, -1236086, -117813]⟩,
   dataP [971765870425191, 471879221837023, 106878599363448, 13180955469008, 402596600805, -193596448745, -46540235803, -5486631652, -221863201, 52926675, 13634827, 1646749, 79791],
   dataP [11873525394192, 2669146433931, 323795898185, 27227817260, 1679067042, 67526244, -16546, -304141, -30984, -1455, 56, 19, 2],
   dataP [288060835968791, 117380863798, -4440104225, -733545201, -81441098, -5804991, -75540, 48283, 8086, 699, 16, -6, -1]⟩

def row19 : Row :=
  ⟨grid 18320073164100,
   ⟨dataP [592406895763228, 105645887220054, -4664456998884, -640413860429, -44292973480, 126546783, 437979442, 51552544, 1572452, -383348, -66168, -3838, 308],
    dataP [1660220060085044, -132817374314511, -28170984429377, -2693723964870, -11578950171, 36503256485, 5347152800, 235108353, -42844849, -9330286, -696415, 35188, 14807],
    dataP [-3697638523725216, 56514621206225, 327482342783, -22152599694, -2065032309, -112853071, 544371, 837436, 84940, 2212, -517, -80, -4]⟩,
   ⟨dataP [-2875209355003, 1785329057710, -5765086337, -14070041474, -2257993177, -136962930, 13196938, 3856617],
    dataP [12106104787953, 510562066693, -413629860290, -112742406592, -10735703133, 690462692, 336775874, 40727733],
    dataP [-34048371702109, 737197834216, 11095011575, -240864949, -63354441, -6843439, -289950, 32535]⟩,
   ⟨dataP [-15643979714462, 4146288025839, 146219098834, -14632692796, -4590819590, -480072270, -1742716, 6750501],
    dataP [25628427938674, 5800400899835, -105289250525, -210157093562, -35274230578, -1232084335, 523545116, 106781531],
    dataP [-78675873844982, 1232064000445, 32705002006, 143968030, -93305371, -14645453, -1051443, 15154]⟩,
   dataP [2309290544943179, 866745070273136, 124389172833807, 732698983320, -2804314389866, -493246629583, -25329236437, 5264731115, 1290592733, 107078666, -5942021, -2730463, -312881],
   dataP [18185058526894, 3651200921199, 387701973902, 27348433318, 1249361272, 15868570, -3141630, -292503, -4604, 1629, 189, 5, -1],
   dataP [288258626819365, 78617730520, -7977164959, -991492563, -67730769, 392056, 703643, 81565, 2390, -621, -106, -6, 1]⟩

def row20 : Row :=
  ⟨grid 16603541924572,
   ⟨dataP [771857026756099, 72273292393664, -7531798253144, -661922188950, -4862509788, 5248205357, 479227497, -15827945, -6720262, -392465, 46621, 8897, 199],
    dataP [1287029209996221, -241675633545030, -33026862934419, -528005851737, 412414407242, 49646568613, -1092257005, -840361678, -66937124, 5820728, 1561809, 67068, -16562],
    dataP [-3588897904870609, 52073854567244, 122071202665, -30831841787, -1909526334, -6916429, 10639463, 812234, -25383, -9045, -466, 52, 9]⟩,
   ⟨dataP [377521406044, 1397387773983, -114920960270, -24025755854, -1139091917, 232357132, 40162760, 469012],
    dataP [10690445323721, -2251524247706, -952345693064, -80339475157, 14067281930, 3579798428, 116832475, -59181433],
    dataP [-32605416957560, 702057382502, 6433800027, -734034910, -86818587, -2661024, 561750, 75624]⟩,
   ⟨dataP [-7381911141375, 3976914386078, -54431040580, -46774642140, -4555466422, 218391352, 90213167, 5596160],
    dataP [34386040108206, 1963767733753, -1640488494145, -296938484900, 5486106406, 7509094823, 737740285, -69389080],
    dataP [-76208986338622, 1227706077642, 24889321635, -903700683, -182054397, -11083409, 677028, 173708]⟩,
   dataP [4368742843999594, 1121745999048787, 27113062264729, -27963743693069, -4211697635205, 110719169980, 99739456346, 9085243261, -887625063, -264830599, -12519793, 3368863, 576193],
   dataP [26760437412786, 4950774460572, 469560864525, 27456931469, 783466137, -24635047, -3363633, -5788, 20833, 1103, -116, -18, 0],
   dataP [288371795336454, 32334957771, -12250386829, -1011613747, -4580164, 8454736, 753023, -26895, -10781, -617, 76, 14, 0]⟩

def row21 : Row :=
  ⟨grid 16071516139332,
   ⟨dataP [879979666265748, 34125647378807, -10368701728799, -402913977583, 55102316981, 5589229964, -381914559, -77686796, 1758819, 1035952, 15542, -13086, -694],
    dataP [686970072711745, -350480206676674, -22123372543256, 3603190478991, 512387269759, -32200034112, -9601555471, 73943825, 156165226, 5803644, -2232563, -191102, 27258],
    dataP [-3486209162068417, 50468830547569, -95604821411, -40061013343, -1058587867, 132175017, 10671305, -661742, -113215, 2469, 1217, 15, -13]⟩,
   ⟨dataP [2491346638315, 634320746453, -241071152737, -17012492171, 2523091224, 377731655, -23221647, -6991672],
    dataP [2273883492032, -6046107794848, -795540092842, 131185043758, 29870924410, -1570527188, -773003509, -6040825],
    dataP [-31205815308930, 693187126583, 46701526, -1269076320, -55739452, 7117143, 816493, -45591]⟩,
   ⟨dataP [-179068617485, 3014139225308, -372883918162, -54018464130, 2576508588, 964293810, 2086856, -15291431],
    dataP [29967960132959, -6902218770990, -2442475346666, 70011151799, 71813829348, 2028589790, -1555556030, -122326336],
    dataP [-73706405983706, 1267037891082, 13814581014, -2328583116, -179318104, 9023568, 2113311, -11921]⟩,
   dataP [6414775936351841, 777718801774903, -189156493300934, -35925946688304, 2815910234059, 1009277438291, -8990851580, -21882414456, -916076109, 390987368, 36836097, -5727534, -966270],
   dataP [38541989452296, 6910628992195, 606451357661, 29195512310, 323086700, -46862009, -869680, 237191, 3378, -2250, -75, 22, 1],
   dataP [288380493968173, -26162712193, -16444329064, -579375167, 90425798, 8760759, -633811, -123927, 3040, 1665, 23, -21, -1]⟩

def row22 : Row :=
  ⟨grid 16398716729592,
   ⟨dataP [904350122401287, -10746057914659, -11600785737772, 181768670064, 77835545366, -3321412941, -803650211, 56343253, 8982617, -939462, -100429, 15363, 1056],
    dataP [-74861100332833, -391066461701711, 7867683448156, 5498077060978, -225765137946, -87284882003, 5476935586, 1363831322, -120125982, -20569694, 2462598, 295396, -48021],
    dataP [-3384977206336800, 50578961913449, -365888331583, -44646254370, 686844665, 184769967, -7053598, -1363864, 86954, 11850, -1146, -108, 16]⟩,
   ⟨dataP [2700888690411, -450032694682, -272020400218, 12403118957, 3739699252, -277653097, -54853725, 6015122],
    dataP [-11710887108783, -7082053099539, 452862958776, 220300623672, -18647698723, -5395520784, 577696492, 111843425],
    dataP [-29816246321544, 690499017449, -8610568913, -1422286718, 46125590, 10386663, -630567, -104280]⟩,
   ⟨dataP [4016421515626, 1024722355740, -591380341401, -2404804640, 8989433861, -133300609, -144774176, 5760065],
    dataP [7781637120171, -13992168792071, -525360750870, 497135947965, 816020298, -13302104478, 316324520, 301958829],
    dataP [-71111897695638, 1315828430195, -3617422390, -3308337602, 10588304, 25506034, -436741, -277220]⟩,
   dataP [6994928050704054, -267050033429134, -283193180922251, 15458528760135, 7493206724843, -563404043184, -163918708675, 16485523918, 3178740163, -422556538, -55795984, 9889280, 881563],
   dataP [55223933431163, 9923330515440, 819788984184, 31744430821, -152499923, -44382543, 1597381, 15773, -25107, 736, 254, -16, -2],
   dataP [288257477763842, -98129257716, -17960823384, 368415996, 123885747, -5675210, -1280233, 93282, 14302, -1537, -160, 25, 2]⟩

def row23 : Row :=
  ⟨grid 17008828571936,
   ⟨dataP [837026279003002, -55528228432565, -9667470415949, 655346517009, 19216129702, -7647645762, 339519887, 62989887, -8845651, -110941, 122901, -8261, -993],
    dataP [-798811700204004, -315362314830457, 32896044791843, 1646016114655, -651071319312, 27110355025, 8327448443, -1126930693, -42130082, 21811015, -1131424, -259804, 40123],
    dataP [-3283815844269483, 50376426203957, -654763201510, -37019500951, 2156661771, 41735659, -15938801, 636762, 96747, -12401, -118, 139, -9]⟩,
   ⟨dataP [811780577947, -1358067695522, -145713125102, 29502613105, -421175381, -400904597, 42429098, 2771556],
    dataP [-22854615393383, -3560396966185, 1155688570216, -28987878096, -30311632811, 3751628349, 357792769, -117141813],
    dataP [-28456217090073, 663801433289, -16666902497, -849881707, 111260268, -942883, -959155, 82164]⟩,
   ⟨dataP [3770510710694, -1190393418779, -455267626647, 52998476181, 2424565584, -976993176, 47819141, 11560080],
    dataP [-19093756185993, -11277201888988, 1786269562076, 149020726090, -69555118586, 3307606450, 1340776514, -203133905],
    dataP [-68473259444336, 1309203923055, -23343319608, -2642958406, 213271651, 6716175, -2371473, 100468]⟩,
   dataP [5506906230993544, -1086379864831504, -81980567834643, 43087455451486, -2238263551910, -827115824209, 130488024171, 5586749176, -3248375862, 187077672, 47305522, -7966230, -183250],
   dataP [79106400712689, 14157911315363, 1082925845352, 32244828229, -607224680, -38682155, -1926, -192462, 7489, 1595, -195, -2, 2],
   dataP [287988002124815, -169304958411, -14358439176, 1115314760, 26979426, -12364094, 576276, 100066, -14429, -153, 198, -14, -2]⟩

def row24 : Row :=
  ⟨grid 20071081846263,
   ⟨dataP [676921405810265, -104163273033520, -7618261437070, 915006536876, -57696778473, -3036358772, 1050005945, -92259214, -2171591, 1550645, -172763, 507, 2475],
    dataP [-1325660551459574, -201512454307792, 41192630968343, -3076252619107, -267483344830, 94006339658, -8712731517, -438011941, 219183022, -23630613, -528499, 498997, -62415],
    dataP [-3177439386085395, 55560701057783, -1163572001099, -31003920766, 3466561890, -180341921, -6885226, 2214823, -174172, -3166, 2281, -235, 1]⟩,
   ⟨dataP [-2560163215195, -1914426902849, 12009042961, 25845755987, -3598699713, 154030920, 42213208, -9033901],
    dataP [-25909837509984, 310492279473, 712865523958, -185575249074, 11547759883, 3366322088, -865388650, 58053674],
    dataP [-27094736108578, 688318726187, -26993984877, -90392440, 122862256, -12322534, 347544, 105726]⟩,
   ⟨dataP [-425561578741, -2843883852174, -163800777659, 69389532789, -6067252662, -142462129, 131020358, -16900268],
    dataP [-34957080927786, -4282107526978, 1906724109505, -287448802277, -8412892693, 10073791086, -1495124762, -4641225],
    dataP [-65752543696671, 1390959143028, -48058817155, -1387157852, 329200525, -22009402, -471271, 322128]⟩,
   dataP [3118013841537628, -1153859326654053, 129109300789444, 15029596312488, -6589993132655, 732429476343, 43069166693, -24588496636, 2981011156, 74305423, -76977270, 10500410, -13600],
   dataP [115436303021319, 22786117609225, 1771695267901, 41061222855, -2096374885, -117205453, -3671821, 42589, 33285, -2728, 21, 31, -4],
   dataP [287562305468352, -254966016234, -10190533321, 1519210628, -98792900, -4526145, 1698619, -152661, -3122, 2499, -283, 1, 4]⟩

def row25 : Row :=
  ⟨grid 22821603566350,
   ⟨dataP [427201216439964, -143877203923416, -4376052849172, 623120330293, -79014802690, 5296297036, 80488977, -73692724, 10686817, -772275, -14965, 12796, -1911],
    dataP [-1600433767932088, -80266534018238, 26631498106973, -3999409097107, 315499067795, 9912815011, -7124864378, 1118418358, -82218923, -3860761, 2063691, -306998, 20927],
    dataP [-3064256563864617, 57168735833224, -1661953786804, -14339204703, 2647138782, -272314946, 15570078, 144126, -153512, 20134, -1332, -20, 18]⟩,
   ⟨dataP [-6410002889979, -1850058663603, 130109677284, 7947475383, -1990055719, 343210421, -31708478, -190511],
    dataP [-23479114853419, 1628665275971, -46766207551, -73816955842, 20384910720, -2445675003, 5651748, 55065004],
    dataP [-25745873086726, 654201532885, -32634554389, 743335561, 51587119, -8978455, 1100550, -76721]⟩,
   ⟨dataP [-6697508430976, -3206758434398, 165174442832, 38136186234, -5558660225, 656222366, -31422874, -5774959],
    dataP [-38064501588956, 326943174970, 523356855588, -209630000645, 36934500019, -2361808959, -442896212, 147520203],
    dataP [-63007138101724, 1338452667621, -64657451808, 714877724, 212782701, -24573852, 2181446, -74208]⟩,
   dataP [1284040667421872, -656343178749781, 147783584002366, -15534795308360, -613811090923, 527210681889, -96509939572, 8104270036, 429225960, -254514967, 41637046, -3095048, -214036],
   dataP [172573813544469, 35050457676732, 2540493948380, 25234489430, -5935006211, -281586908, -1277683, 697802, 8797, -1388, 226, -26, 1],
   dataP [286983589601169, -320282053468, -4145052014, 1020282335, -131197376, 9001724, 97213, -118336, 17461, -1284, -21, 21, -3]⟩

def row26 : Row :=
  ⟨grid 20520952653685,
   ⟨dataP [141537198688900, -139898506187419, -1765769406381, 147731676620, -22623742004, 2083466131, -117012482, 2039445, 562513, -93621, 8814, -521, 5],
    dataP [-1680113620713870, -12449625810473, 8434862762721, -1327498455001, 142855789563, -9829648644, 143839740, 73215492, -12813222, 1292132, -78176, -227, 785],
    dataP [-2961746615618167, 45641017281725, -1376181191182, -1453965705, 554635287, -69222546, 5380717, -263862, 4462, 922, -142, 12, -1]⟩,
   ⟨dataP [-9418725042580, -1174831767374, 121307005885, 911523792, -136281183, 41221476, -7179319, 670111],
    dataP [-20851915185338, 956982205073, -141869957888, 5207057837, 2316718298, -553743941, 66811730, -4343795],
    dataP [-24615544337485, 484891966307, -22414572093, 674977770, 5564706, -982590, 148434, -17749]⟩,
   ⟨dataP [-11988621246830, -2051966801789, 242173347465, 10310336655, -959052215, 128819850, -15532633, 1033071],
    dataP [-36580371969563, 786925263135, -53355816339, -22413416514, 7440439085, -1143011131, 99885799, -2052516],
    dataP [-60691224597390, 993711576553, -46319110441, 1235211569, 47931455, -4393193, 440009, -39196]⟩,
   dataP [465394155508554, -231309894415668, 54563200484927, -7828013785681, 673065292375, -11761762331, -7031358200, 1405530914, -159421046, 10713598, 34833, -129252, 21414],
   dataP [248393341687051, 40276847813964, 2050995493282, -21707585361, -5560398131, -141822604, 4473508, 356419, 196, -147, -12, -1, 0],
   dataP [286365863605708, -294942880512, -467420463, 237738650, -37089406, 3459583, -197928, 3826, 889, -152, 14, -1, 0]⟩

theorem pass00 : test row26 row00 = true := by decide +kernel
theorem pass01 : test row00 row01 = true := by decide +kernel
theorem pass02 : test row01 row02 = true := by decide +kernel
theorem pass03 : test row02 row03 = true := by decide +kernel
theorem pass04 : test row03 row04 = true := by decide +kernel
theorem pass05 : test row04 row05 = true := by decide +kernel
theorem pass06 : test row05 row06 = true := by decide +kernel
theorem pass07 : test row06 row07 = true := by decide +kernel
theorem pass08 : test row07 row08 = true := by decide +kernel
theorem pass09 : test row08 row09 = true := by decide +kernel
theorem pass10 : test row09 row10 = true := by decide +kernel
theorem pass11 : test row10 row11 = true := by decide +kernel
theorem pass12 : test row11 row12 = true := by decide +kernel
theorem pass13 : test row12 row13 = true := by decide +kernel
theorem pass14 : test row13 row14 = true := by decide +kernel
theorem pass15 : test row14 row15 = true := by decide +kernel
theorem pass16 : test row15 row16 = true := by decide +kernel
theorem pass17 : test row16 row17 = true := by decide +kernel
theorem pass18 : test row17 row18 = true := by decide +kernel
theorem pass19 : test row18 row19 = true := by decide +kernel
theorem pass20 : test row19 row20 = true := by decide +kernel
theorem pass21 : test row20 row21 = true := by decide +kernel
theorem pass22 : test row21 row22 = true := by decide +kernel
theorem pass23 : test row22 row23 = true := by decide +kernel
theorem pass24 : test row23 row24 = true := by decide +kernel
theorem pass25 : test row24 row25 = true := by decide +kernel
theorem pass26 : test row25 row26 = true := by decide +kernel

def row (i : Fin 27) : Row :=
  match i.val with
  | 0 => row00
  | 1 => row01
  | 2 => row02
  | 3 => row03
  | 4 => row04
  | 5 => row05
  | 6 => row06
  | 7 => row07
  | 8 => row08
  | 9 => row09
  | 10 => row10
  | 11 => row11
  | 12 => row12
  | 13 => row13
  | 14 => row14
  | 15 => row15
  | 16 => row16
  | 17 => row17
  | 18 => row18
  | 19 => row19
  | 20 => row20
  | 21 => row21
  | 22 => row22
  | 23 => row23
  | 24 => row24
  | 25 => row25
  | _ => row26

theorem forward (i : Fin 27) : test (row i) (row (i+1)) = true := by
  fin_cases i
  · exact pass01
  · exact pass02
  · exact pass03
  · exact pass04
  · exact pass05
  · exact pass06
  · exact pass07
  · exact pass08
  · exact pass09
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
  · exact pass16
  · exact pass17
  · exact pass18
  · exact pass19
  · exact pass20
  · exact pass21
  · exact pass22
  · exact pass23
  · exact pass24
  · exact pass25
  · exact pass26
  · exact pass00
open Bio.prion_general_incidence_global_stability

theorem row_good (i : Fin 27) : check (row i) = true := by
  have h := forward (i-1)
  simp only [sub_add_cancel, test, Bool.and_eq_true] at h
  exact h.2

theorem all_good (i : Fin 27) : GoodChart F₀ (chart (row i)) r.val w.val :=
  chart_ok _ (row_good i)

theorem all_seams (i : Fin 27) (u v : ℝ) :
    chart (row i) (1,u,v) = chart (row (i+1)) (-1,u,v) := by
  have h := forward i
  simp only [test, Bool.and_eq_true] at h
  exact seam h.1 u v

theorem all_safe {z : State} (hz : z ∈ ⋃ i : Fin 27, chart (row i) '' box r.val w.val) :
    0 < 1 + (1/128) * z.2.1 - (1/128)^2 * Real.exp z.1 ∧ z.2.2 ≤ -8 := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  obtain ⟨p,hp,rfl⟩ := hi
  exact safe _ (row_good i) p hp


end Tube

namespace Bio.prion_general_incidence_global_stability
/-- Some admissible parameters (the witness) are not GAS. -/
theorem not_gas_somewhere :
    ∃ lam τ δ μ ω Mp γ p : ℝ, Admissible lam τ δ μ ω Mp γ p ∧
      ¬ GloballyAsymptoticallyStable lam τ δ μ ω Mp γ p := by
  let Z : Fin 27 → State → State := fun i => Tube.chart (Tube.row i)
  have hc := isCompact_of_charts (G := F₀) Z Tube.r.val Tube.w.val Tube.all_good
  have hv := viable_of_charts F₀ F0_smooth Z Tube.r.val Tube.w.val
    ⟨Tube.r_pos, Tube.w_pos⟩ Tube.all_good (fun i u v _ _ => Tube.all_seams i u v)
  have hm : (0,0,0) ∈ box Tube.r.val Tube.w.val := by
    exact ⟨by norm_num, by simpa using Tube.r_pos.le, by simpa using Tube.w_pos.le⟩
  have hx : Z 0 (0,0,0) ∈ ⋃ i, Z i '' box Tube.r.val Tube.w.val :=
    Set.mem_iUnion.mpr ⟨0, _, hm, rfl⟩
  obtain ⟨z, _, hs, hz⟩ := global_trap F0_smooth hc hv hx
  exact statement_of_trapped_solution ⟨z, hs, fun _ ht => Tube.all_safe (hz ht)⟩

/-- The first branch of the statement is false. -/
theorem gas_branch_false :
    ¬ (∀ lam τ δ μ ω Mp γ p : ℝ, Admissible lam τ δ μ ω Mp γ p →
        GloballyAsymptoticallyStable lam τ δ μ ω Mp γ p) := by
  intro h
  obtain ⟨lam, τ, δ, μ, ω, Mp, γ, p, hadm, hng⟩ := not_gas_somewhere
  exact hng (h lam τ δ μ ω Mp γ p hadm)

/-- So the statement is equivalent to its periodic-orbit branch. -/
theorem statement_iff_periodic_branch :
    ((∀ lam τ δ μ ω Mp γ p : ℝ, Admissible lam τ δ μ ω Mp γ p →
        GloballyAsymptoticallyStable lam τ δ μ ω Mp γ p) ∨
      (∃ lam τ δ μ ω Mp γ p : ℝ, Admissible lam τ δ μ ω Mp γ p ∧
        HasPeriodicOrbit lam τ δ μ ω Mp γ p)) ↔
    (∃ lam τ δ μ ω Mp γ p : ℝ, Admissible lam τ δ μ ω Mp γ p ∧
        HasPeriodicOrbit lam τ δ μ ω Mp γ p) :=
  ⟨fun h => h.resolve_left gas_branch_false, Or.inr⟩

/-- The two branch types above are exactly the statement's. -/
example : type_of% @statement =
    ((∀ lam τ δ μ ω Mp γ p : ℝ, Admissible lam τ δ μ ω Mp γ p →
        GloballyAsymptoticallyStable lam τ δ μ ω Mp γ p) ∨
      (∃ lam τ δ μ ω Mp γ p : ℝ, Admissible lam τ δ μ ω Mp γ p ∧
        HasPeriodicOrbit lam τ δ μ ω Mp γ p)) := rfl

end Bio.prion_general_incidence_global_stability

/-! ## Orbit interface (shared by the arithmetic and flow halves; do not edit)

`lift Z p` is the velocity of chart `Z` pulled back to parameter space, `phaseField Z p` the same
vector divided by its phase component. `ChartContracts Z r₁ r₂ c` is the per-chart two-point
estimate of `../codex_contraction/REPORT.md` ("active_upper"): on the box, at equal phase, the
transverse components of the phase field contract at rate `c > 0` in the weighted sup norm. -/

namespace Bio.prion_general_incidence_global_stability

noncomputable def lift (Z : State → State) (p : State) : State :=
  (fderiv ℝ Z p).inverse (F₀ (Z p))

noncomputable def phaseField (Z : State → State) (p : State) : State :=
  (1, (lift Z p).2.1 / (lift Z p).1, (lift Z p).2.2 / (lift Z p).1)

def ChartContracts (Z : State → State) (r₁ r₂ c : ℝ) : Prop :=
  0 < c ∧ (∀ p ∈ box r₁ r₂, 0 < (lift Z p).1) ∧
  ∀ U ∈ box r₁ r₂, ∀ V ∈ box r₁ r₂, U.1 = V.1 → ∀ ρ : ℝ, 0 < ρ →
    ((U.2.1 - V.2.1 = ρ * r₁ → |U.2.2 - V.2.2| ≤ ρ * r₂ →
        (phaseField Z U).2.1 - (phaseField Z V).2.1 < -(c * ρ * r₁)) ∧
     (U.2.2 - V.2.2 = ρ * r₂ → |U.2.1 - V.2.1| ≤ ρ * r₁ →
        (phaseField Z U).2.2 - (phaseField Z V).2.2 < -(c * ρ * r₂)))

/-- The orbit at the witness, with derivatives at every real time. -/
def PeriodicWitness : Prop :=
  ∃ x : ℝ → ℝ × ℝ × ℝ, ∃ T : ℝ, 0 < T ∧
    (∀ t : ℝ, x t ∈ octant ∧
      HasDerivAt x (field 1 (1/8192) (1/16384) 1 512 1 (1/640) 0 (x t)) t) ∧
    Function.Periodic x T ∧ ∃ t : ℝ, 0 < t ∧ x t ≠ x 0

end Bio.prion_general_incidence_global_stability

/-! ## Contraction at fixed chart phase -/
namespace Bio.prion_general_incidence_global_stability
namespace ContractArith
open Tube
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/- Four rational tests. The phase tolerance is used both for a velocity
   and for its change per unit transverse displacement. -/
def phaseTol : Fr := ⟨1,524288,by decide⟩
def decay (R : Row) := R.h * (⟨7,128,by decide⟩ : Fr)

def expGap (f p : Poly) (m D : Fr) := pn p * D + ee f p m D
def neB (R : Row) := expGap R.C.x R.E (whole 1) (delta R).x
def nkB (R : Row) := expGap R.C.y R.K scale (delta R).y
def nwB (R : Row) := expGap (argW R) R.W (whole 1) (widW R)
def fxB (R : Row) := dx R + ((major R).x + (remB R (dx R)).x)

def extraB (R : Row) : Col Fr :=
  let de := (delta R).x
  let dk := (delta R).y
  ⟨R.h*Tube.a*(neB R*de) + (R.h + Tube.a*pn (tangent R).x)*(nkB R*dk) +
     Tube.a*nkB R*dx R + Tube.a*fxB R*((pn R.K + nkB R)*dk),
   R.h*d1*(neB R*de), R.h*ai*(nwB R*widW R)⟩

def targetB (R : Row) := Col.zip (· + ·) (Col.zip spread (p₁ R) (p₂ R)) (extraB R)
def secErr (R : Row) := Col.zip (· + ·) (targetB R)
  (Col.map ((phaseTol + phase) * ·) (drift R))

def secTest (R : Row) : Bool :=
  let z := secErr R
  let budget := fun (k b : Fr) =>
    low R * (b * (R.h*k*(whole 1 - whole 3*phaseTol) - (whole 1 + phaseTol)*decay R))
  let ph := low R * (phaseTol - phase)
  (dot (eps R) (sizes (area R))).lt ph &&
  (dot z (sizes (area R))).lt ph &&
  (perm (speed R) z (sizes R.V)).lt (budget k₁ r) &&
  (perm (speed R) (sizes R.U) z).lt (budget k₂ w)

theorem sec00 : secTest row00 = true := by decide +kernel
theorem sec01 : secTest row01 = true := by decide +kernel
theorem sec02 : secTest row02 = true := by decide +kernel
theorem sec03 : secTest row03 = true := by decide +kernel
theorem sec04 : secTest row04 = true := by decide +kernel
theorem sec05 : secTest row05 = true := by decide +kernel
theorem sec06 : secTest row06 = true := by decide +kernel
theorem sec07 : secTest row07 = true := by decide +kernel
theorem sec08 : secTest row08 = true := by decide +kernel
theorem sec09 : secTest row09 = true := by decide +kernel
theorem sec10 : secTest row10 = true := by decide +kernel
theorem sec11 : secTest row11 = true := by decide +kernel
theorem sec12 : secTest row12 = true := by decide +kernel
theorem sec13 : secTest row13 = true := by decide +kernel
theorem sec14 : secTest row14 = true := by decide +kernel
theorem sec15 : secTest row15 = true := by decide +kernel
theorem sec16 : secTest row16 = true := by decide +kernel
theorem sec17 : secTest row17 = true := by decide +kernel
theorem sec18 : secTest row18 = true := by decide +kernel
theorem sec19 : secTest row19 = true := by decide +kernel
theorem sec20 : secTest row20 = true := by decide +kernel
theorem sec21 : secTest row21 = true := by decide +kernel
theorem sec22 : secTest row22 = true := by decide +kernel
theorem sec23 : secTest row23 = true := by decide +kernel
theorem sec24 : secTest row24 = true := by decide +kernel
theorem sec25 : secTest row25 = true := by decide +kernel
theorem sec26 : secTest row26 = true := by decide +kernel

theorem row_sec (i : Fin 27) : secTest (row i) = true := by
  fin_cases i
  · exact sec00
  · exact sec01
  · exact sec02
  · exact sec03
  · exact sec04
  · exact sec05
  · exact sec06
  · exact sec07
  · exact sec08
  · exact sec09
  · exact sec10
  · exact sec11
  · exact sec12
  · exact sec13
  · exact sec14
  · exact sec15
  · exact sec16
  · exact sec17
  · exact sec18
  · exact sec19
  · exact sec20
  · exact sec21
  · exact sec22
  · exact sec23
  · exact sec24
  · exact sec25
  · exact sec26

def allowance (k b c : ℝ) := b * (k*(1 - 3*phaseTol.val) - (1 + phaseTol.val)*c)

structure Confirmed (R : Row) (c : ℝ) : Prop where
  cpos : 0 < c
  old : (dot (eps R) (sizes (area R))).val < (low R).val * (phaseTol.val - phase.val)
  ph : (dot (secErr R) (sizes (area R))).val < (low R).val * (phaseTol.val - phase.val)
  u : (perm (speed R) (secErr R) (sizes R.V)).val <
    (low R).val * allowance (R.h.val*k₁.val) r.val c
  v : (perm (speed R) (sizes R.U) (secErr R)).val <
    (low R).val * allowance (R.h.val*k₂.val) w.val c

theorem confirm (R : Row) (h : Verified R) (hc : secTest R = true) :
    Confirmed R (decay R).val := by
  simp only [secTest, Bool.and_eq_true, val_lt, val_mul, val_sub, val_add, val_whole,
    Int.cast_one, Int.cast_ofNat] at hc
  refine ⟨?_, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
  rw [decay, val_mul]
  exact mul_pos h.hpos (by norm_num [Fr.val])

theorem tol_pos : 0 < phaseTol.val := by norm_num [phaseTol, Fr.val]
theorem tol_small : 3 * phaseTol.val < 1 := by norm_num [phaseTol, Fr.val]

/-- The extra phase test tightens the original estimate on the correction. -/
theorem velocity_phase (R : Row) (t : Pt) (h : Verified R) {c : ℝ} (hc : Confirmed R c) :
    |(velocity R t).x - 1| < phaseTol.val := by
  have ha := values_bound (area R) t
  rw [area_eq] at ha
  have hb : |(correction R t).x| < phaseTol.val - phase.val :=
    budget_lt h.positive (jac_lower R t) (dot_bound (residual R t h) ha) hc.old
  change |1 - tilt t - (correction R t).x - 1| < phaseTol.val
  rw [abs_lt] at hb ⊢
  have ht := abs_le.mp (tilt_bound t)
  constructor <;> linarith

/-- The explicit certificate velocity is scaled by the chart's time step. -/
theorem lift_eq_velocity (R : Row) (t : Pt) (h : Verified R) :
    lift (chart R) t.param = R.h.val⁻¹ • state (velocity R t) := by
  have hd := chart_regular R t h
  have hi : (fderiv ℝ (chart R) t.param).IsInvertible :=
    ⟨(fderiv ℝ (chart R) t.param).toContinuousLinearEquivOfDetNeZero hd,
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hd⟩
  apply hi.inverse_apply_eq.mpr
  change F₀ (state (point R t)) = fderiv ℝ (chart R) t.param _
  rw [map_smul, chart_deriv, velocity_ok R t h, ← state_field]
  change _ = R.h.val⁻¹ • R.h.val • state (field3 (point R t))
  rw [inv_smul_smul₀ h.hpos.ne']

theorem phase_eq_velocity (R : Row) (t : Pt) (h : Verified R) :
    phaseField (chart R) t.param =
      (1, (velocity R t).m / (velocity R t).x, (velocity R t).y / (velocity R t).x) := by
  rw [phaseField, lift_eq_velocity R t h]
  change (1, R.h.val⁻¹ * (velocity R t).m / (R.h.val⁻¹ * (velocity R t).x),
    R.h.val⁻¹ * (velocity R t).y / (R.h.val⁻¹ * (velocity R t).x)) = _
  rw [mul_div_mul_left _ _ (inv_ne_zero h.hpos.ne'), mul_div_mul_left _ _ (inv_ne_zero h.hpos.ne')]

theorem solve_act (p q b v : Col ℝ) (hd : det p q b ≠ 0) :
    solve p q b (act p q b v) = v := by
  apply col_ext <;> simp only [solve] <;> apply (div_eq_iff hd).mpr <;>
    simp only [det, dot, cross, act, plus3, by3, Col.map, Col.zip] <;> ring


/- Differences divided by a positive scale. The direction is itself
   represented by a point of the transverse box. -/
def dif (ρ x y : ℝ) := (x-y)/ρ
def dif3 (ρ : ℝ) := Col.zip (dif ρ)

theorem dif_mul {ρ : ℝ} (hρ : 0 < ρ) (x y : ℝ) : ρ * dif ρ x y = x-y :=
  mul_div_cancel₀ _ hρ.ne'

structure Pair (t u z : Pt) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  st : t.s = z.s
  su : u.s = z.s
  du : t.u - u.u = ρ * z.u
  dv : t.v - u.v = ρ * z.v

structure ExpEst (ρ X Y P z : ℝ) (N D Pn : Fr) : Prop where
  valBound : |X-P| ≤ N.val
  err : |dif ρ X Y - P*z| ≤ N.val * D.val
  size : |dif ρ X Y| ≤ (Pn.val + N.val) * D.val

/-- Apply the mean value inequality to the exponential minus its
    linear predictor. The error stays proportional to the displacement. -/
theorem exp_secant (f p : Poly) (m D : Fr) (hm : 0 ≤ m.val) (ht : valid f D = true)
    {s x y z ρ : ℝ} (hs : |s| ≤ 1) (hx : |x| ≤ D.val) (hy : |y| ≤ D.val)
    (hz : |z| ≤ D.val) (hρ : 0 < ρ) (hd : x-y = ρ*z) :
    ExpEst ρ (m.val * Real.exp (ev f s + x)) (m.val * Real.exp (ev f s + y))
      (ev p s) z (expGap f p m D) D (pn p) := by
  let F := fun t => m.val * Real.exp (ev f s + t)
  let N := (expGap f p m D).val
  have b (t : ℝ) (hb : |t| ≤ D.val) : |F t - ev p s| ≤ N := by
    dsimp only [N, expGap, F]
    rw [val_add, val_mul]
    refine le_trans (le_of_eq ?_) (ab_add (ab_mul (ev_bound p hs) hb)
      (exp_tube f p m D hm ht hs hb))
    congr 1
    ring
  have he : |dif ρ (F x) (F y) - ev p s*z| ≤ N * D.val := by
    let I := Set.Icc (-D.val) D.val
    have dF (t : ℝ) (_ : t ∈ I) :
        HasDerivWithinAt (fun v => F v - ev p s*v) (F t - ev p s) I t := by
      apply HasDerivAt.hasDerivWithinAt
      simpa only [F, mul_one] using!
        ((((hasDerivAt_id' t).const_add (ev f s)).exp.const_mul m.val).sub
          ((hasDerivAt_id' t).const_mul (ev p s)))
    have bd (t : ℝ) (ht' : t ∈ I) : ‖F t - ev p s‖ ≤ N := by
      rw [Real.norm_eq_abs]
      exact b t (abs_le.mpr ht')
    have q := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun t => F t - ev p s) dF bd (convex_Icc _ _)
      (show y ∈ I from abs_le.mp hy) (show x ∈ I from abs_le.mp hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hd, abs_mul, abs_of_pos hρ] at q
    have nn := (abs_nonneg _).trans (b x hx)
    apply le_of_mul_le_mul_left _ hρ
    rw [← abs_of_pos hρ, ← abs_mul, abs_of_pos hρ, mul_sub, dif_mul hρ]
    have eq : F x - F y - ρ*(ev p s*z) = F x - ev p s*x - (F y - ev p s*y) := by
      linear_combination ev p s * hd
    rw [eq, mul_left_comm ρ]
    exact q.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hρ.le) nn)
  refine ⟨b x hx, he, ?_⟩
  rw [add_mul]
  have e := ab_add (ab_mul (ev_bound p hs) hz) he
  rw [add_sub_cancel] at e
  exact e


theorem offsets_change (b d : Col Poly) {t u z : Pt} {ρ : ℝ} (H : Pair t u z ρ) :
    minus3 (offsets b d t.s t.u t.v) (offsets b d u.s u.u u.v) =
      by3 ρ (offsets b d z.s z.u z.v) := by
  apply col_ext <;>
    simp only [offsets, H.st, H.su, sub_eq_iff_eq_add.mp H.du, sub_eq_iff_eq_add.mp H.dv,
      minus3, plus3, by3, Col.zip, Col.map] <;> ring

theorem inc_change (R : Row) {t u z : Pt} {ρ : ℝ} (H : Pair t u z ρ) :
    (inc R t).x - (inc R u).x = ρ * (inc R z).x ∧
    (inc R t).m - (inc R u).m = ρ * (inc R z).m ∧
    (inc R t).y - (inc R u).y = ρ * (inc R z).y := by
  have e := offsets_change R.U R.V H
  exact ⟨congrArg Col.x e, congrArg Col.m e, congrArg Col.y e⟩

theorem ex_secant (R : Row) (h : Verified R) {t u z : Pt} {ρ : ℝ} (H : Pair t u z ρ) :
    ExpEst ρ (eX (point R t)) (eX (point R u)) (ev R.E z.s) (inc R z).x
      (neB R) (delta R).x (pn R.E) := by
  have b := exp_secant _ R.E (whole 1) _ (by simp) h.eok z.hs
    (offsets_bound R.U R.V t).xle (offsets_bound R.U R.V u).xle
    (offsets_bound R.U R.V z).xle H.pos (inc_change R H).1
  simp only [val_whole, Int.cast_one, one_mul] at b
  change ExpEst ρ (Real.exp (ev R.C.x t.s + (inc R t).x))
    (Real.exp (ev R.C.x u.s + (inc R u).x)) _ _ _ _ _
  rw [H.st, H.su]
  exact b

theorem ky_secant (R : Row) (h : Verified R) {t u z : Pt} {ρ : ℝ} (H : Pair t u z ρ) :
    ExpEst ρ (kY (point R t)) (kY (point R u)) (ev R.K z.s) (inc R z).y
      (nkB R) (delta R).y (pn R.K) := by
  change ExpEst ρ (scale.val * Real.exp (ev R.C.y t.s + (inc R t).y))
    (scale.val * Real.exp (ev R.C.y u.s + (inc R u).y)) _ _ _ _ _
  rw [H.st, H.su]
  exact exp_secant _ _ _ _ (by norm_num [scale]) h.kok z.hs
    (offsets_bound R.U R.V t).yle (offsets_bound R.U R.V u).yle
    (offsets_bound R.U R.V z).yle H.pos (inc_change R H).2.2

def wInc (R : Row) (t : Pt) := Tube.g.val * ((inc R t).x - (inc R t).y)

theorem wxy_secant (R : Row) (h : Verified R) {t u z : Pt} {ρ : ℝ} (H : Pair t u z ρ) :
    ExpEst ρ (wXY (point R t)) (wXY (point R u)) (ev R.W z.s) (wInc R z)
      (nwB R) (widW R) (pn R.W) := by
  have bd (p : Pt) : |wInc R p| ≤ (widW R).val := by
    have d := offsets_bound R.U R.V p
    rw [widW, val_mul, val_add]
    exact ab_mul (ab_self g_nn) (ab_sub d.xle d.yle)
  have eq (p : Pt) : wXY (point R p) = Real.exp (ev (argW R) p.s + wInc R p) := by
    unfold wXY
    congr 1
    simp only [point, combine, wInc, inc, argW, plus3, Col.zip, values, Col.map, ev_sc, ev_sub]
    ring
  have hd : wInc R t - wInc R u = ρ * wInc R z := by
    unfold wInc
    linear_combination Tube.g.val * (inc_change R H).1 - Tube.g.val * (inc_change R H).2.2
  have b := exp_secant _ R.W (whole 1) _ (by simp) h.wok z.hs (bd t) (bd u) (bd z) H.pos hd
  simp only [val_whole, Int.cast_one, one_mul] at b
  rw [eq t, eq u, H.st, H.su]
  exact b


/- Control the change in the scaled field before solving the chart system. -/
def fStep (R : Row) (z : Pt) := offsets (f₁ R) (f₂ R) z.s z.u z.v

theorem target_x_offset (R : Row) (u : Pt) (h : Verified R) :
    |(target R u).x - ev (tangent R).x u.s| ≤ (fxB R).val := by
  have b : |(lin R u).x - (target R u).x| ≤ ((major R).x + (remB R (dx R)).x).val :=
    (residual_linear R u h).xle
  have d : |(fStep R u).x| ≤ (dx R).val := (offsets_bound (f₁ R) (f₂ R) u).xle
  rw [fxB, val_add]
  refine le_trans (le_of_eq ?_) (ab_sub d b)
  congr 1
  change _ = (fStep R u).x - (ev (tangent R).x u.s + (fStep R u).x - (target R u).x)
  ring

theorem point_m_change (R : Row) {t u z : Pt} {ρ : ℝ} (H : Pair t u z ρ) :
    (point R t).m - (point R u).m = ρ * (inc R z).m := by
  change ev R.C.m t.s + (inc R t).m - (ev R.C.m u.s + (inc R u).m) = _
  rw [H.st, H.su, add_sub_add_left_eq_sub]
  exact (inc_change R H).2.1

theorem ak_nn (p : Col ℝ) : 0 ≤ Tube.a.val * kY p :=
  mul_nonneg a_nn (mul_nonneg (by norm_num [scale]) (Real.exp_pos _).le)

theorem weighted_target (R : Row) (t : Pt) :
    (1 + Tube.a.val*kY (point R t)) * (target R t).x =
      R.h.val * ((point R t).m - Tube.a.val*eX (point R t) - kY (point R t)) := by
  have hp := add_pos_of_pos_of_nonneg zero_lt_one (ak_nn (point R t))
  simp only [target, by3, Col.map, field3]
  rw [mul_left_comm, mul_div_cancel₀ _ hp.ne']

/-- Clear the denominators at each endpoint before subtraction.
    The second endpoint contributes to the coefficient of the change in k. -/
theorem target_x_dif (R : Row) {t u z : Pt} {ρ : ℝ} (H : Pair t u z ρ) :
    (1 + Tube.a.val*kY (point R t)) * dif ρ (target R t).x (target R u).x =
      R.h.val*(inc R z).m - R.h.val*Tube.a.val*dif ρ (eX (point R t)) (eX (point R u)) -
      (R.h.val + Tube.a.val*(target R u).x)*dif ρ (kY (point R t)) (kY (point R u)) := by
  apply mul_left_cancel₀ H.pos.ne'
  linear_combination
    (1 + Tube.a.val*kY (point R t)) * dif_mul H.pos (target R t).x (target R u).x +
    weighted_target R t - weighted_target R u + R.h.val * point_m_change R H +
    R.h.val*Tube.a.val * dif_mul H.pos (eX (point R t)) (eX (point R u)) +
    (R.h.val + Tube.a.val*(target R u).x) * dif_mul H.pos (kY (point R t)) (kY (point R u))

theorem target_m_dif (R : Row) {t u z : Pt} {ρ : ℝ} (H : Pair t u z ρ) :
    dif ρ (target R t).m (target R u).m =
      -(R.h.val*Tube.a.val)*(inc R z).m - R.h.val*d1.val*dif ρ (eX (point R t)) (eX (point R u)) := by
  have e := dif_mul H.pos (target R t).m (target R u).m
  apply mul_left_cancel₀ H.pos.ne'
  simp only [target, by3, Col.map, field3] at e ⊢
  linear_combination e - R.h.val*Tube.a.val * point_m_change R H +
    R.h.val*d1.val * dif_mul H.pos (eX (point R t)) (eX (point R u))

theorem target_y_dif (R : Row) {t u z : Pt} {ρ : ℝ} (H : Pair t u z ρ) :
    dif ρ (target R t).y (target R u).y =
      R.h.val*ai.val*dif ρ (wXY (point R t)) (wXY (point R u)) := by
  have e := dif_mul H.pos (target R t).y (target R u).y
  apply mul_left_cancel₀ H.pos.ne'
  simp only [target, by3, Col.map, field3] at e ⊢
  linear_combination e - R.h.val*ai.val * dif_mul H.pos (wXY (point R t)) (wXY (point R u))

theorem unweight {x b l : ℝ} (hl : 0 ≤ l) (h : |(1+l)*x| ≤ b) : |x| ≤ b := by
  rw [abs_mul, abs_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hl)] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right hl)).trans h


/-- The extra terms in the first component after keeping the linear
    polynomial cancellations. -/
def errorX (R : Row) (t u z : Pt) (ρ : ℝ) :=
  R.h.val*Tube.a.val*(dif ρ (eX (point R t)) (eX (point R u)) - ev R.E z.s*(inc R z).x) +
  (R.h.val + Tube.a.val*ev (tangent R).x z.s)*
    (dif ρ (kY (point R t)) (kY (point R u)) - ev R.K z.s*(inc R z).y) +
  Tube.a.val*(kY (point R t) - ev R.K z.s)*(fStep R z).x +
  Tube.a.val*((target R u).x - ev (tangent R).x z.s)*dif ρ (kY (point R t)) (kY (point R u))

theorem errorX_bound (R : Row) (h : Verified R) {t u z : Pt} {ρ : ℝ} (H : Pair t u z ρ) :
    |errorX R t u z ρ| ≤ (extraB R).x.val := by
  have he := ex_secant R h H
  have hk := ky_secant R h H
  have hx := target_x_offset R u h
  rw [H.su] at hx
  have hh := ab_self h.hpos.le
  have ha := ab_self a_nn
  simp only [extraB, val_add, val_mul]
  exact ab_add (ab_add (ab_add
    (ab_mul (ab_mul hh ha) he.err)
    (ab_mul (ab_add hh (ab_mul ha (ev_bound (tangent R).x z.hs))) hk.err))
    (ab_mul (ab_mul ha hk.valBound) (offsets_bound (f₁ R) (f₂ R) z).xle))
    (ab_mul (ab_mul ha hx) hk.size)

/-- The scaled field secant differs from the predicted linear change by
    the linear polynomial residuals and the exponential error terms. -/
theorem target_secant (R : Row) (h : Verified R) {t u z : Pt} {ρ : ℝ} (H : Pair t u z ρ) :
    Bnd (minus3 (fStep R z) (dif3 ρ (target R t) (target R u))) (targetB R) := by
  have b := offsets_bound (p₁ R) (p₂ R) z
  have hh := ab_self h.hpos.le
  constructor
  · change |(fStep R z).x - dif ρ (target R t).x (target R u).x| ≤
      ((Col.zip spread (p₁ R) (p₂ R)).x + (extraB R).x).val
    rw [val_add]
    apply unweight (ak_nn (point R t))
    refine le_trans (le_of_eq ?_) (ab_add b.xle (errorX_bound R h H))
    congr 1
    rw [mul_sub, target_x_dif R H]
    simp only [errorX, fStep, inc, offsets, plus3, by3, Col.zip, values, Col.map,
      p₁, p₂, linear, G, ev_add, ev_sub, ev_mul, ev_sc, ev_const, val_mul]
    ring
  · change |(fStep R z).m - dif ρ (target R t).m (target R u).m| ≤
      ((Col.zip spread (p₁ R) (p₂ R)).m + (extraB R).m).val
    rw [val_add, target_m_dif R H]
    have hb : |R.h.val*d1.val*(dif ρ (eX (point R t)) (eX (point R u)) -
        ev R.E z.s*(inc R z).x)| ≤ (extraB R).m.val := by
      simp only [extraB, val_mul]
      exact ab_mul (ab_mul hh (ab_self d1_nn)) (ex_secant R h H).err
    refine le_trans (le_of_eq ?_) (ab_add b.mle hb)
    congr 1
    simp only [fStep, inc, offsets, plus3, by3, Col.zip, values, Col.map,
      p₁, p₂, linear, ev_add, ev_mul, ev_sc, val_mul]
    ring
  · change |(fStep R z).y - dif ρ (target R t).y (target R u).y| ≤
      ((Col.zip spread (p₁ R) (p₂ R)).y + (extraB R).y).val
    rw [val_add, target_y_dif R H]
    have hb : |R.h.val*ai.val*(dif ρ (wXY (point R t)) (wXY (point R u)) -
        ev R.W z.s*wInc R z)| ≤ (extraB R).y.val := by
      simp only [extraB, val_mul]
      exact ab_mul (ab_mul hh (ab_self (by norm_num [ai]))) (wxy_secant R h H).err
    refine le_trans (le_of_eq ?_) (ab_sub b.yle hb)
    congr 1
    simp only [fStep, wInc, inc, offsets, plus3, by3, Col.zip, values, Col.map,
      p₁, p₂, linear, ev_sub, ev_mul, ev_sc, val_mul]
    ring


/- Change of the chart Jacobian. Only its first column varies. -/
def moving (R : Row) (t : Pt) :=
  offsets (Col.map pd R.U) (Col.map pd R.V) t.s t.u t.v

def prediction (R : Row) (z : Pt) : Col ℝ :=
  ⟨-tilt z, -(R.h.val*k₁.val)*z.u, -(R.h.val*k₂.val)*z.v⟩

def secCorrection (R : Row) (t u z : Pt) (ρ : ℝ) :=
  minus3 (prediction R z) (dif3 ρ (velocity R t) (velocity R u))

theorem J_prediction (R : Row) {t z : Pt} (hs : t.s = z.s) :
    J R t (prediction R z) =
      minus3 (minus3 (fStep R z) (moving R z)) (by3 (tilt z) (moving R t)) := by
  apply col_ext <;>
    simp only [J, act, prediction, A, U, V, fStep, f₁, f₂, moving, dir, combine, offsets,
      plus3, minus3, by3, values, Col.zip, Col.map, tilt, ev_sub, ev_sc, val_mul, hs] <;> ring

theorem J_dif (R : Row) {t u z : Pt} {ρ : ℝ} (H : Pair t u z ρ) (v q : Col ℝ) :
    J R t (dif3 ρ v q) =
      minus3 (dif3 ρ (J R t v) (J R u q)) (by3 q.x (moving R z)) := by
  have he : J R t q = plus3 (J R u q) (by3 ρ (by3 q.x (moving R z))) := by
    apply col_ext <;>
      simp only [J, act, A, U, V, moving, combine, offsets, plus3, by3, Col.zip, Col.map,
        H.st, H.su, sub_eq_iff_eq_add.mp H.du, sub_eq_iff_eq_add.mp H.dv] <;> ring
  have hl : J R t (dif3 ρ v q) = dif3 ρ (J R t v) (J R t q) := by
    apply col_ext <;> simp only [J, act, plus3, by3, Col.zip, Col.map, dif3, dif] <;> ring
  rw [hl, he]
  apply col_ext <;> simp only [minus3, dif3, dif, plus3, by3, Col.map, Col.zip] <;>
    field_simp [H.pos.ne'] <;> ring

theorem moving_error (R : Row) (t z : Pt) {s : ℝ} (hs : |s| ≤ phaseTol.val) :
    Bnd (minus3 (by3 s (moving R z)) (by3 (tilt z) (moving R t)))
      (Col.map ((phaseTol + phase) * ·) (drift R)) := by
  have b (v : Pt) : Bnd (moving R v) (drift R) :=
    offsets_bound (Col.map pd R.U) (Col.map pd R.V) v
  constructor <;> simp only [minus3, by3, Col.map, Col.zip, val_mul, val_add, add_mul]
  · exact ab_sub (ab_mul hs (b z).xle) (ab_mul (tilt_bound z) (b t).xle)
  · exact ab_sub (ab_mul hs (b z).mle) (ab_mul (tilt_bound z) (b t).mle)
  · exact ab_sub (ab_mul hs (b z).yle) (ab_mul (tilt_bound z) (b t).yle)

theorem secant_residual (R : Row) (h : Verified R) {c : ℝ} (hc : Confirmed R c)
    {t u z : Pt} {ρ : ℝ} (H : Pair t u z ρ) :
    Bnd (J R t (secCorrection R t u z ρ)) (secErr R) := by
  have subJ (v q : Col ℝ) : J R t (minus3 v q) = minus3 (J R t v) (J R t q) := by
    apply col_ext <;> simp only [J, act, plus3, minus3, by3, Col.map, Col.zip] <;> ring
  have eq : J R t (secCorrection R t u z ρ) =
      plus3 (minus3 (fStep R z) (dif3 ρ (target R t) (target R u)))
        (minus3 (by3 ((velocity R u).x - 1) (moving R z)) (by3 (tilt z) (moving R t))) := by
    rw [secCorrection, subJ, J_prediction R H.st, J_dif R H, velocity_ok R t h, velocity_ok R u h]
    apply col_ext <;> simp only [minus3, plus3, by3, Col.map, Col.zip] <;> ring
  rw [eq]
  exact (target_secant R h H).add (moving_error R t z (velocity_phase R u h hc).le)

/-- Bound all three components of the error in the velocity secant
    by solving the system at the first endpoint. -/
theorem secant_cramer (R : Row) (h : Verified R) {c : ℝ} (hc : Confirmed R c)
    {t u z : Pt} {ρ : ℝ} (H : Pair t u z ρ) :
    |(secCorrection R t u z ρ).x| < phaseTol.val - phase.val ∧
    |(secCorrection R t u z ρ).m| < allowance (R.h.val*k₁.val) r.val c ∧
    |(secCorrection R t u z ρ).y| < allowance (R.h.val*k₂.val) w.val c := by
  have hb := secant_residual R h hc H
  have ha : Bnd (A R t) (speed R) :=
    combine_bound (tangent R) (Col.map pd R.U) (Col.map pd R.V) t
  have hd := jac_lower R t
  have he := values_bound (area R) t
  rw [area_eq] at he
  rw [← solve_act (A R t) (U R t) (V R t) (secCorrection R t u z ρ) (jac_ne R t h)]
  exact ⟨budget_lt h.positive hd (dot_bound hb he) hc.ph,
    budget_lt h.positive hd (det_bound ha hb (values_bound R.V t)) hc.u,
    budget_lt h.positive hd (det_bound ha (values_bound R.U t) hb) hc.v⟩


/- Scalar estimates for passing to the phase field. -/
theorem transverse_bound {v e k b : ℝ} (hk : 0 < k) (hv : |v| ≤ b) (he : |e| < k*b) :
    |-k*v - e| ≤ 2*(k*b) := by
  rw [two_mul]
  exact ab_sub (ab_mul (show |-k| ≤ k by rw [abs_neg, abs_of_pos hk]) hv) he.le

theorem phase_change {x y ρ : ℝ} {z : Pt}
    (h : |-tilt z - dif ρ x y| < phaseTol.val - phase.val) :
    |dif ρ x y| < phaseTol.val := by
  have ht := abs_le.mp (tilt_bound z)
  rw [abs_lt] at h ⊢
  constructor <;> linarith

/-- On an upper active face the loss from dividing by phase speed is
    covered by the allowance in the transverse test. -/
theorem active_upper {X Y S T k b c ρ : ℝ}
    (hk : 0 < k) (hb : 0 < b) (hc : 0 < c) (hρ : 0 < ρ)
    (hS : |S-1| < phaseTol.val) (hT : |T-1| < phaseTol.val)
    (hy : |Y| ≤ 2*(k*b)) (ds : |dif ρ S T| < phaseTol.val)
    (de : |-k*b - dif ρ X Y| < allowance k b c) :
    X/S - Y/T < -(c*ρ*b) := by
  rw [abs_lt] at hS hT
  have hs : 0 < S := by linarith only [hS, tol_small]
  have ht : 0 < T := by linarith only [hT, tol_small]
  have gy : |Y/T| ≤ 3*(k*b) := by
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    calc
      _ ≤ 2*(k*b) := hy
      _ ≤ (3*T)*(k*b) := mul_le_mul_of_nonneg_right
        (by linarith only [hT, tol_small]) (mul_pos hk hb).le
      _ = _ := by ring
  have hnum : dif ρ X Y - (Y/T)*dif ρ S T < -(c*b)*S := by
    have d := (abs_lt.mp de).1
    unfold allowance at d
    have l := (abs_le.mp (ab_mul gy ds.le)).1
    have s := mul_le_mul_of_nonneg_left (show S ≤ 1 + phaseTol.val by linarith only [hS])
      (mul_pos hc hb).le
    linarith only [d, l, s]
  apply lt_of_mul_lt_mul_left _ hs.le
  calc
    S * (X/S - Y/T) = ρ * (dif ρ X Y - (Y/T)*dif ρ S T) := by
      rw [mul_sub, mul_div_cancel₀ _ hs.ne', mul_sub, dif_mul hρ, mul_left_comm ρ, dif_mul hρ]
      field_simp [ht.ne']
      ring
    _ < ρ * (-(c*b)*S) := mul_lt_mul_of_pos_left hnum hρ
    _ = _ := by ring


theorem pair_contraction (R : Row) (h : Verified R) {c : ℝ} (hc : Confirmed R c)
    {t u z : Pt} {ρ : ℝ} (H : Pair t u z ρ) :
    (z.u = r.val → (phaseField (chart R) t.param).2.1 -
      (phaseField (chart R) u.param).2.1 < -(c*ρ*r.val)) ∧
    (z.v = w.val → (phaseField (chart R) t.param).2.2 -
      (phaseField (chart R) u.param).2.2 < -(c*ρ*w.val)) := by
  rw [phase_eq_velocity R t h, phase_eq_velocity R u h]
  obtain ⟨ds, dm, dy⟩ := secant_cramer R h hc H
  have hd := phase_change (z := z) (ρ := ρ) (x := (velocity R t).x) (y := (velocity R u).x) ds
  have hs := velocity_phase R t h hc
  have hs' := velocity_phase R u h hc
  obtain ⟨_, hm, hy⟩ := cramer R u h
  constructor
  · intro hu
    have hk := mul_pos h.hpos k₁_pos
    have b : |(velocity R u).m| ≤ 2*(R.h.val*k₁.val*r.val) := transverse_bound hk u.hu hm
    change |-(R.h.val*k₁.val)*z.u - dif ρ (velocity R t).m (velocity R u).m| < _ at dm
    rw [hu] at dm
    exact active_upper hk r_pos hc.cpos H.pos hs hs' b hd dm
  · intro hv
    have hk := mul_pos h.hpos k₂_pos
    have b : |(velocity R u).y| ≤ 2*(R.h.val*k₂.val*w.val) := transverse_bound hk u.hv hy
    change |-(R.h.val*k₂.val)*z.v - dif ρ (velocity R t).y (velocity R u).y| < _ at dy
    rw [hv] at dy
    exact active_upper hk w_pos hc.cpos H.pos hs hs' b hd dy

theorem normalize_diff {v b ρ : ℝ} (hρ : 0 < ρ) (hv : |v| ≤ ρ*b) :
    ∃ d : ℝ, |d| ≤ b ∧ v = ρ*d := by
  refine ⟨v/ρ, ?_, (mul_div_cancel₀ _ hρ.ne').symm⟩
  rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ, mul_comm]
  exact hv

theorem chart_contracts (R : Row) (h : Verified R) {c : ℝ} (hc : Confirmed R c) :
    ChartContracts (chart R) r.val w.val c := by
  refine ⟨hc.cpos, ?_, ?_⟩
  · intro p hp
    let t : Pt := ⟨p.1, p.2.1, p.2.2, hp.1, hp.2.1, hp.2.2⟩
    change 0 < (lift (chart R) t.param).1
    rw [lift_eq_velocity R t h]
    exact mul_pos (inv_pos.mpr h.hpos) (inward R t h).1
  · intro P hP Q hQ hs ρ hρ
    let t : Pt := ⟨P.1, P.2.1, P.2.2, hP.1, hP.2.1, hP.2.2⟩
    let u : Pt := ⟨Q.1, Q.2.1, Q.2.2, hQ.1, hQ.2.1, hQ.2.2⟩
    constructor
    · intro he hb
      obtain ⟨d,hd,ed⟩ := normalize_diff hρ hb
      let z : Pt := ⟨t.s, r.val, d, t.hs, ab_self r_pos.le, hd⟩
      have H : Pair t u z ρ := ⟨hρ, rfl, hs.symm, he, ed⟩
      exact (pair_contraction R h hc H).1 rfl
    · intro he hb
      obtain ⟨d,hd,ed⟩ := normalize_diff hρ hb
      let z : Pt := ⟨t.s, d, w.val, t.hs, hd, ab_self w_pos.le⟩
      have H : Pair t u z ρ := ⟨hρ, rfl, hs.symm, ed, he⟩
      exact (pair_contraction R h hc H).2 rfl

end
end ContractArith

theorem all_contract (i : Fin 27) :
    ∃ c : ℝ, ChartContracts (Tube.chart (Tube.row i)) Tube.r.val Tube.w.val c := by
  have h := Tube.verify _ (Tube.row_good i)
  exact ⟨_, ContractArith.chart_contracts _ h (ContractArith.confirm _ h (ContractArith.row_sec i))⟩

end Bio.prion_general_incidence_global_stability

namespace Bio.prion_general_incidence_global_stability
namespace OrbitFlow
noncomputable section
open scoped NNReal

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

lemma regular {Z : State → State} {r w : ℝ} {p : State}
    (h : GoodChart F₀ Z r w) (hp : p ∈ box r w) :
    (fderiv ℝ Z p).IsInvertible :=
  ⟨_, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ (h.2 p hp).1⟩

/-- Identify the existential velocity with the pullback used in the phase field. -/
lemma lift_spec {Z : State → State} {r w : ℝ} {p : State}
    (h : GoodChart F₀ Z r w) (hp : p ∈ box r w) :
    fderiv ℝ Z p (lift Z p) = F₀ (Z p) ∧ 0 < (lift Z p).1 ∧
    (p.2.1 = r → (lift Z p).2.1 < 0) ∧ (p.2.1 = -r → 0 < (lift Z p).2.1) ∧
    (p.2.2 = w → (lift Z p).2.2 < 0) ∧ (p.2.2 = -w → 0 < (lift Z p).2.2) := by
  obtain ⟨_, q, heq, hq⟩ := h.2 p hp
  have he : lift Z p = q := (regular h hp).inverse_apply_eq.mpr heq.symm
  rw [he]
  exact ⟨heq, hq⟩

lemma lift_smooth {Z : State → State} {r w : ℝ} {p : State}
    (h : GoodChart F₀ Z r w) (hp : p ∈ box r w) :
    ContDiffAt ℝ 1 (lift Z) p := by
  have hd : ContDiff ℝ 1 (fderiv ℝ Z) := h.1.fderiv_right (by norm_num)
  have hi : ContDiffAt ℝ 1 (fun y => (fderiv ℝ Z y).inverse) p :=
    (regular h hp).contDiffAt_map_inverse.comp p hd.contDiffAt
  exact hi.clm_apply (F0_smooth.comp (h.1.of_le (by norm_num))).contDiffAt

lemma phase_smooth {Z : State → State} {r w : ℝ} {p : State}
    (h : GoodChart F₀ Z r w) (hp : p ∈ box r w) :
    ContDiffAt ℝ 1 (phaseField Z) p := by
  have hl := lift_smooth h hp
  have hn := (lift_spec h hp).2.1.ne'
  exact contDiffAt_const.prodMk
    ((hl.snd.fst.div hl.fst hn).prodMk (hl.snd.snd.div hl.fst hn))

lemma phase_inward {Z : State → State} {r w : ℝ} {p : State}
    (h : GoodChart F₀ Z r w) (hp : p ∈ box r w) :
    (p.2.1 = r → (phaseField Z p).2.1 < 0) ∧ (p.2.1 = -r → -(phaseField Z p).2.1 < 0) ∧
    (p.2.2 = w → (phaseField Z p).2.2 < 0) ∧ (p.2.2 = -w → -(phaseField Z p).2.2 < 0) := by
  obtain ⟨_, hs, hu, hu', hv, hv'⟩ := lift_spec h hp
  exact ⟨fun e => div_neg_of_neg_of_pos (hu e) hs,
    fun e => neg_neg_of_pos (div_pos (hu' e) hs),
    fun e => div_neg_of_neg_of_pos (hv e) hs,
    fun e => neg_neg_of_pos (div_pos (hv' e) hs)⟩

/-- Local regularity on the compact set suffices for a uniform restart time. -/
lemma local_uniform_on (G : State → State) {S : Set State}
    (h : ∀ x ∈ S, ContDiffAt ℝ 1 G x) (hc : IsCompact S) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ S, ∃ z : ℝ → State,
      z 0 = x ∧ Solves G z (Icc 0 d) := by
  refine hc.induction_on (p := fun U => ∃ d : ℝ, 0 < d ∧ ∀ x ∈ U, ∃ z : ℝ → State,
    z 0 = x ∧ Solves G z (Icc 0 d)) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun x hx => (notMem_empty x hx).elim⟩
  · rintro A B hAB ⟨d, hd, flow⟩
    exact ⟨d, hd, fun x hx => flow x (hAB hx)⟩
  · rintro A B ⟨d, hd, f⟩ ⟨e, he, g⟩
    refine ⟨min d e, lt_min hd he, ?_⟩
    rintro x (hx | hx)
    · obtain ⟨z, hz, hs⟩ := f x hx
      exact ⟨z, hz, solves_sub hs (Icc_subset_Icc_right (min_le_left d e))⟩
    · obtain ⟨z, hz, hs⟩ := g x hx
      exact ⟨z, hz, solves_sub hs (Icc_subset_Icc_right (min_le_right d e))⟩
  · intro x hx
    obtain ⟨U, hU, flow⟩ := ivp_near G x (h x hx)
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, flow⟩

/-- Compare with a moving face. At equality the slope of the slack is positive. -/
lemma below_right {f g : ℝ → ℝ} {u v t b : ℝ} (ht : t ∈ Ico 0 b)
    (df : HasDerivWithinAt f u (Icc 0 b) t) (dg : HasDerivWithinAt g v (Icc 0 b) t)
    (h : f t ≤ g t) (hin : f t = g t → u < v) :
    ∀ᶠ x in 𝓝[>] t, f x ≤ g x := by
  have dr : HasDerivWithinAt (g - f) (v - u) (Ioi t) t :=
    ((dg.sub df).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)).mono Ioi_subset_Ici_self
  rcases h.eq_or_lt with he | hl
  · have lim : Tendsto (slope (g - f) t) (𝓝[>] t) (𝓝 (v - u)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t by simp)).mp dr
    have pos : ∀ᶠ x in 𝓝[>] t, 0 < slope (g - f) t x :=
      lim (Ioi_mem_nhds (sub_pos.mpr (hin he)))
    filter_upwards [self_mem_nhdsWithin, pos] with x hx hpos
    have hs := (slope_pos_iff_of_le (mem_Ioi.mp hx).le).mp hpos
    simpa only [Pi.sub_apply, he, sub_self, sub_nonneg] using hs.le
  · have pos : ∀ᶠ x in 𝓝[>] t, 0 < (g - f) x :=
      dr.continuousWithinAt (Ioi_mem_nhds (show 0 < (g - f) t from sub_pos.mpr hl))
    exact pos.mono fun _ hx => (sub_pos.mp hx).le

lemma bound_right {f g : ℝ → ℝ} {u v t b : ℝ} (ht : t ∈ Ico 0 b)
    (df : HasDerivWithinAt f u (Icc 0 b) t) (dg : HasDerivWithinAt g v (Icc 0 b) t)
    (h : |f t| ≤ g t) (hi : f t = g t → u < v) (lo : f t = -g t → -u < v) :
    ∀ᶠ x in 𝓝[>] t, |f x| ≤ g x := by
  have up := below_right ht df dg (abs_le.mp h).2 hi
  have dn := below_right ht df.neg dg (neg_le.mpr (abs_le.mp h).1)
    (fun e => lo (neg_eq_iff_eq_neg.mp e))
  filter_upwards [up, dn] with x h₁ h₂
  exact abs_le.mpr ⟨neg_le.mp h₂, h₁⟩

/-- Continuous induction on the intersection keeps all four inequalities
simultaneously, including times when several faces are active. -/
lemma four_slacks {b : ℝ} {u v r w du dv dr dw : ℝ → ℝ}
    (hu : ∀ t ∈ Icc 0 b, HasDerivWithinAt u (du t) (Icc 0 b) t)
    (hv : ∀ t ∈ Icc 0 b, HasDerivWithinAt v (dv t) (Icc 0 b) t)
    (hr : ∀ t ∈ Icc 0 b, HasDerivWithinAt r (dr t) (Icc 0 b) t)
    (hw : ∀ t ∈ Icc 0 b, HasDerivWithinAt w (dw t) (Icc 0 b) t)
    (h0 : |u 0| ≤ r 0 ∧ |v 0| ≤ w 0)
    (hin : ∀ t ∈ Ico 0 b, |u t| ≤ r t → |v t| ≤ w t →
      (u t = r t → du t < dr t) ∧ (u t = -r t → -du t < dr t) ∧
      (v t = w t → dv t < dw t) ∧ (v t = -w t → -dv t < dw t)) :
    ∀ t ∈ Icc 0 b, |u t| ≤ r t ∧ |v t| ≤ w t := by
  let S := {t | |u t| ≤ r t} ∩ {t | |v t| ≤ w t}
  have cu : ContinuousOn u (Icc 0 b) := fun t ht => (hu t ht).continuousWithinAt
  have cv : ContinuousOn v (Icc 0 b) := fun t ht => (hv t ht).continuousWithinAt
  have cr : ContinuousOn r (Icc 0 b) := fun t ht => (hr t ht).continuousWithinAt
  have cw : ContinuousOn w (Icc 0 b) := fun t ht => (hw t ht).continuousWithinAt
  have hclosed : IsClosed (S ∩ Icc 0 b) := by
    unfold S
    rw [inter_comm, inter_inter_distrib_left]
    exact (isClosed_Icc.isClosed_le cu.abs cr).inter (isClosed_Icc.isClosed_le cv.abs cw)
  suffices hh : Icc 0 b ⊆ S from fun _ ht => hh ht
  apply hclosed.Icc_subset_of_forall_mem_nhdsWithin h0
  rintro t ⟨⟨hut, hvt⟩, ht⟩
  have ht' := Ico_subset_Icc_self ht
  obtain ⟨i, j, k, l⟩ := hin t ht hut hvt
  exact (bound_right ht (hu t ht') (hr t ht') hut i j).and
    (bound_right ht (hv t ht') (hw t ht') hvt k l)

lemma phase_eq {Z : State → State} {b : ℝ} {p : ℝ → State}
    (hs : Solves (phaseField Z) p (Icc 0 b)) (h0 : (p 0).1 = -1)
    {t : ℝ} (ht : t ∈ Icc 0 b) : (p t).1 = -1 + t := by
  have der (s : ℝ) (hs' : s ∈ Icc 0 b) :
      HasDerivWithinAt (fun x => (p x).1 - x) 0 (Icc 0 b) s := by
    have hd : HasDerivWithinAt (fun x => (p x).1) 1 (Icc 0 b) s :=
      (hasFDerivAt_id (𝕜 := ℝ) (p s)).fst.comp_hasDerivWithinAt s (hs s hs')
    simpa only [sub_self] using hd.fun_sub (hasDerivAt_id' s).hasDerivWithinAt
  have hc : ContinuousOn (fun x => (p x).1 - x) (Icc 0 b) :=
    fun s hs' => (der s hs').continuousWithinAt
  have hh := constant_of_has_deriv_right_zero hc
    (fun s hs' => (der s (Ico_subset_Icc_self hs')).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs')) t ht
  exact sub_eq_iff_eq_add.mp (by simpa only [h0, sub_zero] using hh)

lemma du {Z : State → State} {b : ℝ} {p : ℝ → State}
    (hs : Solves (phaseField Z) p (Icc 0 b)) (t : ℝ) (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt (fun x => (p x).2.1) (phaseField Z (p t)).2.1 (Icc 0 b) t :=
  (hasFDerivAt_id (𝕜 := ℝ) (p t)).snd.fst.comp_hasDerivWithinAt t (hs t ht)

lemma dv {Z : State → State} {b : ℝ} {p : ℝ → State}
    (hs : Solves (phaseField Z) p (Icc 0 b)) (t : ℝ) (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt (fun x => (p x).2.2) (phaseField Z (p t)).2.2 (Icc 0 b) t :=
  (hasFDerivAt_id (𝕜 := ℝ) (p t)).snd.snd.comp_hasDerivWithinAt t (hs t ht)

lemma stay_to_exit {Z : State → State} {r w b : ℝ} {p : ℝ → State}
    (h : GoodChart F₀ Z r w) (hb : b ≤ 2)
    (hs : Solves (phaseField Z) p (Icc 0 b)) (hp : p 0 ∈ box r w) (h0 : (p 0).1 = -1) :
    MapsTo p (Icc 0 b) (box r w) := by
  have phase (t : ℝ) (ht : t ∈ Icc 0 b) : |(p t).1| ≤ 1 := by
    rw [phase_eq hs h0 ht, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have faces := four_slacks (du hs) (dv hs)
    (dr := fun _ => 0) (dw := fun _ => 0)
    (fun t _ => (hasDerivAt_const t r).hasDerivWithinAt)
    (fun t _ => (hasDerivAt_const t w).hasDerivWithinAt)
    hp.2 (fun t ht hu hv => phase_inward h
      (p := p t) ⟨phase t (Ico_subset_Icc_self ht), hu, hv⟩)
  exact fun t ht => ⟨phase t ht, faces t ht⟩

/-- Restart only while the phase has not reached the outgoing face.
The last segment may overshoot, and is restricted before applying the barrier. -/
lemma phase_segment {Z : State → State} {r w : ℝ}
    (h : GoodChart F₀ Z r w) {x : State} (hx : x ∈ box r w) (h0 : x.1 = -1) :
    ∃ p : ℝ → State, p 0 = x ∧ Solves (phaseField Z) p (Icc 0 2) ∧
      MapsTo p (Icc 0 2) (box r w) := by
  obtain ⟨d, hd, flow⟩ := local_uniform_on (phaseField Z)
    (fun _ hp => phase_smooth h hp) (isCompact_box r w)
  let Reach := fun b : ℝ => ∃ p : ℝ → State, p 0 = x ∧ Solves (phaseField Z) p (Icc 0 b)
  have cut {b : ℝ} (hb : 2 ≤ b) (hs : Reach b) : Reach 2 := by
    obtain ⟨p, hp, hs⟩ := hs
    exact ⟨p, hp, solves_sub hs (Icc_subset_Icc_right hb)⟩
  have steps (n : ℕ) : Reach 2 ∨ Reach (n * d + d) := by
    induction n with
    | zero =>
      right
      simpa only [Nat.cast_zero, zero_mul, zero_add] using flow x hx
    | succ n ih =>
      rcases ih with done | hs
      · exact Or.inl done
      let b := (n : ℝ) * d + d
      have hb : 0 < b := add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) hd.le) hd
      rcases le_total 2 b with he | he
      · exact Or.inl (cut he hs)
      obtain ⟨p, hp, hs⟩ := hs
      have hpB : p b ∈ box r w :=
        stay_to_exit h he hs (by rwa [hp]) (by rwa [hp]) (right_mem_Icc.mpr hb.le)
      obtain ⟨q, hq, hq'⟩ := flow (p b) hpB
      have hshift : Solves (phaseField Z) (fun t => q (t + -b)) (Icc b (b + d)) := by
        simpa only [sub_neg_eq_add, zero_add, add_comm d b] using solves_shift hq' (-b)
      have hj : p b = q (b + -b) := by rw [add_neg_cancel, hq]
      rw [Nat.cast_succ, add_mul, one_mul]
      exact Or.inr ⟨_, (if_pos hb.le).trans hp, paste hb (lt_add_of_pos_right b hd) hs hshift hj⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / d)
  have h2 : Reach 2 := (steps n).elim id (cut
    (((div_lt_iff₀ hd).mp hn).trans (lt_add_of_pos_right _ hd)).le)
  obtain ⟨p, hp, hs⟩ := h2
  exact ⟨p, hp, hs, stay_to_exit h le_rfl hs (by rwa [hp]) (by rwa [hp])⟩

/- The transverse section and its weighted sup metric. -/
def r : ℝ := Tube.r.val
def w : ℝ := Tube.w.val
lemma rpos : 0 < r := Tube.r_pos
lemma wpos : 0 < w := Tube.w_pos

def unitBox : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1
abbrev Point := ↥unitBox

lemma complete_box : IsComplete unitBox :=
  (isClosed_Icc.prod isClosed_Icc).isComplete

def decode (u : Point) : State := (-1, u.val.1 * r, u.val.2 * w)

lemma mul_mem {x a : ℝ} (ha : 0 < a) (hx : x ∈ Icc (-1) 1) : |x * a| ≤ a := by
  rw [abs_mul, abs_of_pos ha]
  exact mul_le_of_le_one_left ha.le (abs_le.mpr hx)

lemma decode_mem (u : Point) : decode u ∈ box r w :=
  ⟨show |(-1 : ℝ)| ≤ 1 by norm_num, mul_mem rpos u.property.1, mul_mem wpos u.property.2⟩

lemma div_mem {x a : ℝ} (ha : 0 < a) (hx : |x| ≤ a) : x / a ∈ Icc (-1) 1 := by
  apply abs_le.mp
  rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, one_mul]
  exact hx

def encode (p : State) (hp : p ∈ box r w) : Point :=
  ⟨(p.2.1 / r, p.2.2 / w), div_mem rpos hp.2.1, div_mem wpos hp.2.2⟩

lemma encode_entry {p : State} (hp : p ∈ box r w) {u : Point} (e : p = decode u) :
    encode p hp = u := by
  subst p
  apply Subtype.ext
  exact Prod.ext (mul_div_cancel_right₀ _ rpos.ne') (mul_div_cancel_right₀ _ wpos.ne')

lemma decode_encode {p : State} (hp : p ∈ box r w) :
    decode (encode p hp) = (-1, p.2.1, p.2.2) :=
  Prod.ext rfl (Prod.ext (div_mul_cancel₀ _ rpos.ne') (div_mul_cancel₀ _ wpos.ne'))

lemma dist_le_iff_faces {p q : State} (hp : p ∈ box r w) (hq : q ∈ box r w) (D : ℝ) :
    dist (encode p hp) (encode q hq) ≤ D ↔
      |p.2.1 - q.2.1| ≤ D * r ∧ |p.2.2 - q.2.2| ≤ D * w := by
  change max |p.2.1 / r - q.2.1 / r| |p.2.2 / w - q.2.2 / w| ≤ D ↔ _
  rw [max_le_iff, ← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos rpos, abs_of_pos wpos,
    div_le_iff₀ rpos, div_le_iff₀ wpos]

/-- At every active face the derivative of the signed difference is
strictly below the derivative of the corresponding moving radius. -/
lemma contacts {Z : State → State} {c D : ℝ} (hc : ChartContracts Z r w c)
    {p q : State} (hp : p ∈ box r w) (hq : q ∈ box r w) (he : p.1 = q.1)
    (hD : 0 < D) (hu : |p.2.1 - q.2.1| ≤ D * r) (hv : |p.2.2 - q.2.2| ≤ D * w) :
    (p.2.1 - q.2.1 = D * r →
      (phaseField Z p).2.1 - (phaseField Z q).2.1 < -(c * D * r)) ∧
    (p.2.1 - q.2.1 = -(D * r) →
      -((phaseField Z p).2.1 - (phaseField Z q).2.1) < -(c * D * r)) ∧
    (p.2.2 - q.2.2 = D * w →
      (phaseField Z p).2.2 - (phaseField Z q).2.2 < -(c * D * w)) ∧
    (p.2.2 - q.2.2 = -(D * w) →
      -((phaseField Z p).2.2 - (phaseField Z q).2.2) < -(c * D * w)) := by
  have up := hc.2.2 p hp q hq he D hD
  have dn := hc.2.2 q hq p hp he.symm D hD
  refine ⟨fun e => up.1 e hv, ?_, fun e => up.2 e hu, ?_⟩
  · intro e
    rw [neg_sub]
    exact dn.1 (by rw [← neg_sub, e, neg_neg]) (by rwa [abs_sub_comm])
  · intro e
    rw [neg_sub]
    exact dn.2 (by rw [← neg_sub, e, neg_neg]) (by rwa [abs_sub_comm])

lemma radius_deriv (D c a t : ℝ) :
    HasDerivWithinAt (fun x => gronwallBound D (-c) 0 x * a)
      (-(c * gronwallBound D (-c) 0 t * a)) (Icc 0 2) t := by
  simpa only [add_zero, neg_mul] using
    ((hasDerivAt_gronwallBound D (-c) 0 t).mul_const a).hasDerivWithinAt (s := Icc 0 2)

structure Passage (Z : State → State) (u : Point) (p : ℝ → State) : Prop where
  start : p 0 = decode u
  solves : Solves (phaseField Z) p (Icc 0 2)
  mem : MapsTo p (Icc 0 2) (box r w)

lemma left_time : (0 : ℝ) ∈ Icc 0 2 := ⟨le_rfl, by norm_num⟩
lemma right_time : (2 : ℝ) ∈ Icc 0 2 := ⟨by norm_num, le_rfl⟩

lemma Passage.phase {Z : State → State} {u : Point} {p : ℝ → State} (hp : Passage Z u p)
    {t : ℝ} (ht : t ∈ Icc 0 2) : (p t).1 = -1 + t :=
  phase_eq hp.solves (by rw [hp.start]; rfl) ht

/-- A strictly larger initial radius ensures positivity at every contact,
even for passages with identical initial conditions. -/
lemma phase_bound {Z : State → State} {c : ℝ} (hc : ChartContracts Z r w c)
    {u v : Point} {p q : ℝ → State} (hp : Passage Z u p) (hq : Passage Z v q)
    {D : ℝ} (hD : dist u v < D) {t : ℝ} (ht : t ∈ Icc 0 2) :
    dist (encode (p t) (hp.mem ht)) (encode (q t) (hq.mem ht)) ≤ D * Real.exp (-c * t) := by
  let R := gronwallBound D (-c) 0
  have pos (s : ℝ) : 0 < R s := by
    rw [show R s = D * Real.exp (-c * s) from gronwallBound_ε0 _ _ _]
    exact mul_pos (dist_nonneg.trans_lt hD) (Real.exp_pos _)
  have init : |(p 0).2.1 - (q 0).2.1| ≤ R 0 * r ∧ |(p 0).2.2 - (q 0).2.2| ≤ R 0 * w := by
    rw [← dist_le_iff_faces (hp.mem left_time) (hq.mem left_time),
      encode_entry _ hp.start, encode_entry _ hq.start, show R 0 = D from gronwallBound_x0 _ _ _]
    exact hD.le
  rw [← gronwallBound_ε0, dist_le_iff_faces]
  refine four_slacks
    (fun s hs => (du hp.solves s hs).fun_sub (du hq.solves s hs))
    (fun s hs => (dv hp.solves s hs).fun_sub (dv hq.solves s hs))
    (fun s _ => radius_deriv D c r s) (fun s _ => radius_deriv D c w s) init ?_ t ht
  intro s hs hu hv
  have hs' := Ico_subset_Icc_self hs
  exact contacts hc (hp.mem hs') (hq.mem hs') ((hp.phase hs').trans (hq.phase hs').symm)
    (pos s) hu hv

lemma phase_distance {Z : State → State} {c : ℝ} (hc : ChartContracts Z r w c)
    {u v : Point} {p q : ℝ → State} (hp : Passage Z u p) (hq : Passage Z v q)
    {t : ℝ} (ht : t ∈ Icc 0 2) :
    dist (encode (p t) (hp.mem ht)) (encode (q t) (hq.mem ht)) ≤ Real.exp (-c * t) * dist u v := by
  rw [mul_comm (Real.exp _)]
  by_contra! h
  have he := Real.exp_pos (-c * t)
  obtain ⟨D, hd, hd'⟩ := exists_between ((lt_div_iff₀ he).mpr h)
  exact ((lt_div_iff₀ he).mp hd').not_ge (phase_bound hc hp hq hd ht)

def Z (i : Fin 27) : State → State := Tube.chart (Tube.row i)
lemma good (i : Fin 27) : GoodChart F₀ (Z i) r w := Tube.all_good i

lemma has_passage (i : Fin 27) (u : Point) : ∃ p, Passage (Z i) u p := by
  obtain ⟨p, h0, hs, hm⟩ := phase_segment (good i) (decode_mem u) rfl
  exact ⟨p, h0, hs, hm⟩

def path (i : Fin 27) (u : Point) : ℝ → State := Classical.choose (has_passage i u)
lemma path_spec (i : Fin 27) (u : Point) : Passage (Z i) u (path i u) :=
  Classical.choose_spec (has_passage i u)

def step (i : Fin 27) (u : Point) : Point :=
  encode (path i u 2) ((path_spec i u).mem right_time)

lemma step_contracts (i : Fin 27) {c : ℝ} (hc : ChartContracts (Z i) r w c) :
    ∃ K : ℝ≥0, ContractingWith K (step i) := by
  refine ⟨⟨Real.exp (-c * 2), (Real.exp_pos _).le⟩, ?_, ?_⟩
  · change Real.exp (-c * 2) < 1
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc.1) (by norm_num))
  · exact lipschitzWith_iff_dist_le_mul.mpr fun u v =>
      phase_distance hc (path_spec i u) (path_spec i v) right_time

open scoped Fin.NatCast

def walk : ℕ → Point → Point
  | 0 => id
  | n + 1 => step (n : Fin 27) ∘ walk n

/-- A nonempty string of steps is a strict contraction. -/
lemma walk_contracts (hc : ∀ i, ∃ c, ChartContracts (Z i) r w c) (n : ℕ) :
    ∃ K : ℝ≥0, ContractingWith K (walk (n + 1)) := by
  have hs (i : Fin 27) : ∃ K : ℝ≥0, ContractingWith K (step i) := by
    obtain ⟨c, h⟩ := hc i
    exact step_contracts i h
  induction n with
  | zero => exact hs (↑(0 : ℕ))
  | succ n ih =>
    obtain ⟨K, hK, hk⟩ := ih
    obtain ⟨L, hL, hl⟩ := hs (↑(n + 1))
    have hlt : L * K < 1 := (mul_le_of_le_one_right zero_le hK.le).trans_lt hL
    exact ⟨L * K, hlt, hl.comp hk⟩

lemma lap_fixed (hc : ∀ i, ∃ c, ChartContracts (Z i) r w c) :
    ∃! u, walk 27 u = u := by
  let _ : Nonempty Point := ⟨⟨(0,0), by norm_num [unitBox]⟩⟩
  let _ : CompleteSpace Point := complete_box.completeSpace_coe
  obtain ⟨K, hK⟩ := walk_contracts hc 26
  exact ⟨ContractingWith.fixedPoint (walk 27) hK, hK.fixedPoint_isFixedPt,
    fun _ h => hK.fixedPoint_unique h⟩

/- Change from phase to ambient time using the reciprocal phase speed. -/
lemma clock_spec {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 2))
    (hfpos : ∀ t ∈ Icc 0 2, 0 < f t) :
    ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ (∀ t ∈ Icc 0 2, HasDerivAt σ (f t) t) ∧
      (∀ t ∈ Icc 0 2, 0 ≤ σ t) ∧ 0 < σ 2 := by
  let g := IccExtend right_time.1 ((Icc (0 : ℝ) 2).domRestrict f)
  have hg : Continuous g := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp hf)
  let σ := fun t : ℝ => ∫ x in (0 : ℝ)..t, g x
  have h0 : σ 0 = 0 := by simp [σ]
  have hd (t : ℝ) (ht : t ∈ Icc 0 2) : HasDerivAt σ (f t) t := by
    have e : g t = f t := IccExtend_of_mem right_time.1 _ ht
    rw [← e]
    exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hm : StrictMonoOn σ (Icc 0 2) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(hd t ht').deriv]
    exact hfpos t ht'
  exact ⟨σ, h0, hd, fun _ ht => h0.symm.le.trans (hm.monotoneOn left_time ht ht.1),
    h0.symm.trans_lt (hm left_time right_time (by norm_num))⟩

def rate (Y : State → State) (p : State) : ℝ := (lift Y p).1⁻¹

lemma rate_pos {Y : State → State} (h : GoodChart F₀ Y r w) {p : State} (hp : p ∈ box r w) :
    0 < rate Y p := inv_pos.mpr (lift_spec h hp).2.1

lemma rate_cont {Y : State → State} (h : GoodChart F₀ Y r w) {u : Point} {p : ℝ → State}
    (hp : Passage Y u p) : ContinuousOn (fun t => rate Y (p t)) (Icc 0 2) := by
  intro t ht
  have hc : ContinuousAt (rate Y) (p t) :=
    (lift_smooth h (hp.mem ht)).fst.continuousAt.inv₀ (lift_spec h (hp.mem ht)).2.1.ne'
  exact hc.comp_continuousWithinAt (solves_cont hp.solves t ht)

lemma push_phase {Y : State → State} (h : GoodChart F₀ Y r w) {p : State} (hp : p ∈ box r w) :
    fderiv ℝ Y p (phaseField Y p) = rate Y p • F₀ (Y p) := by
  obtain ⟨he, hpos, _⟩ := lift_spec h hp
  have hn : phaseField Y p = rate Y p • lift Y p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (inv_mul_cancel₀ hpos.ne').symm
    · exact div_eq_inv_mul _ _
    · exact div_eq_inv_mul _ _
  rw [hn, map_smul, he]

lemma chart_curve {Y : State → State} (h : GoodChart F₀ Y r w) {u : Point} {p : ℝ → State}
    (hp : Passage Y u p) (t : ℝ) (ht : t ∈ Icc 0 2) :
    HasDerivWithinAt (fun s => Y (p s)) (rate Y (p t) • F₀ (Y (p t))) (Icc 0 2) t := by
  rw [← push_phase h (hp.mem ht)]
  exact ((h.1.differentiable (by norm_num)) (p t)).hasFDerivAt.comp_hasDerivWithinAt t
    (hp.solves t ht)

/-- Uniqueness under a continuous time change. Compactness bounds the
clock rate on the phase interval and the field on the two path images. -/
lemma scaled_unique {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 2)) {x y : ℝ → State}
    (hx : ∀ t ∈ Icc 0 2, HasDerivWithinAt x (f t • F₀ (x t)) (Icc 0 2) t)
    (hy : ∀ t ∈ Icc 0 2, HasDerivWithinAt y (f t • F₀ (y t)) (Icc 0 2) t)
    (h0 : x 0 = y 0) : EqOn x y (Icc 0 2) := by
  have cx : ContinuousOn x (Icc 0 2) := fun t ht => (hx t ht).continuousWithinAt
  have cy : ContinuousOn y (Icc 0 2) := fun t ht => (hy t ht).continuousWithinAt
  let K := x '' Icc 0 2 ∪ y '' Icc 0 2
  have hc : IsCompact K := (isCompact_Icc.image_of_continuousOn cx).union
    (isCompact_Icc.image_of_continuousOn cy)
  have hl : LocallyLipschitz F₀ := fun _ => F0_smooth.contDiffAt.exists_lipschitzOnWith
  obtain ⟨L, hL⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hl.locallyLipschitzOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 left_time)
  have hv (t : ℝ) (ht : t ∈ Ico 0 2) :
      LipschitzOnWith (⟨M, hM0⟩ * L) (fun u => f t • F₀ u) K := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
    intro u hu v hv
    change dist (f t • F₀ u) (f t • F₀ v) ≤ M * (L : ℝ) * dist u v
    rw [dist_smul₀, mul_assoc]
    exact mul_le_mul (hM t (Ico_subset_Icc_self ht)) (hL.dist_le_mul u hu v hv)
      dist_nonneg hM0
  exact ODE_solution_unique_of_mem_Icc_right (v := fun t u => f t • F₀ u) (s := fun _ => K)
    hv cx (fun t ht => (hx t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inl (mem_image_of_mem x (Ico_subset_Icc_self ht)))
    cy (fun t ht => (hy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inr (mem_image_of_mem y (Ico_subset_Icc_self ht))) h0

def entry (i : Fin 27) (u : Point) : State := Z i (decode u)

lemma exit_eq (i : Fin 27) (u : Point) :
    Z i (path i u 2) = entry (i + 1) (step i u) := by
  have hp := path_spec i u
  have he : (path i u 2).1 = 1 := by rw [hp.phase right_time]; norm_num
  unfold entry step
  rw [decode_encode]
  calc
    Z i (path i u 2) = Z i (1, (path i u 2).2.1, (path i u 2).2.2) :=
      congrArg (Z i) (Prod.ext he rfl)
    _ = _ := Tube.all_seams i _ _

/-- Each phase traversal lies on the same ambient solution that entered
the chart. Its terminal clock time is strictly later. -/
lemma step_realized {z : ℝ → State} (hz : Solves F₀ z (Ici 0))
    {b : ℝ} (hb : 0 ≤ b) (i : Fin 27) (u : Point) (he : z b = entry i u) :
    ∃ b' : ℝ, b < b' ∧ z b' = entry (i + 1) (step i u) := by
  let p := path i u
  have hp : Passage (Z i) u p := path_spec i u
  let f := fun t => rate (Z i) (p t)
  have hf : ContinuousOn f (Icc 0 2) := rate_cont (good i) hp
  obtain ⟨σ, h0, hd, hn, h2⟩ := clock_spec hf (fun _ ht => rate_pos (good i) (hp.mem ht))
  have hm : MapsTo (fun t => b + σ t) (Icc 0 2) (Ici 0) :=
    fun t ht => add_nonneg hb (hn t ht)
  have hy (t : ℝ) (ht : t ∈ Icc 0 2) :
      HasDerivWithinAt (fun s => z (b + σ s)) (f t • F₀ (z (b + σ t))) (Icc 0 2) t :=
    (hz _ (hm ht)).scomp t ((hd t ht).const_add b).hasDerivWithinAt hm
  have hj : Z i (p 0) = z (b + σ 0) := by rw [hp.start, h0, add_zero, he]; rfl
  have hagree := scaled_unique hf (chart_curve (good i) hp) hy hj
  exact ⟨b + σ 2, lt_add_of_pos_right _ h2, (hagree right_time).symm.trans (exit_eq i u)⟩

def tube : Set State := ⋃ i, Z i '' box r w

lemma ambient_from_entry (u : Point) :
    ∃ z : ℝ → State, z 0 = entry 0 u ∧ Solves F₀ z (Ici 0) ∧ MapsTo z (Ici 0) tube := by
  have hc := isCompact_of_charts (G := F₀) Z r w good
  have hv := viable_of_charts F₀ F0_smooth Z r w ⟨rpos, wpos⟩ good
    (fun i a b _ _ => Tube.all_seams i a b)
  have he : entry 0 u ∈ tube := mem_iUnion.mpr ⟨0, decode u, decode_mem u, rfl⟩
  exact global_trap F0_smooth hc hv he

lemma travel {z : ℝ → State} (hz : Solves F₀ z (Ici 0)) {u : Point} (he : z 0 = entry 0 u)
    (n : ℕ) : ∃ b : ℝ, 0 ≤ b ∧ (0 < n → 0 < b) ∧ z b = entry (n : Fin 27) (walk n u) := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun hn => False.elim (lt_irrefl _ hn), he⟩
  | succ n ih =>
    obtain ⟨b, hb, _, hentry⟩ := ih
    obtain ⟨b', hlt, hstep⟩ := step_realized hz hb _ _ hentry
    have hp := hb.trans_lt hlt
    refine ⟨b', hp.le, fun _ => hp, ?_⟩
    rw [Nat.cast_succ]
    exact hstep

lemma closed_return (hc : ∀ i, ∃ c, ChartContracts (Z i) r w c) :
    ∃ z : ℝ → State, Solves F₀ z (Ici 0) ∧ MapsTo z (Ici 0) tube ∧
      ∃ P : ℝ, 0 < P ∧ z P = z 0 := by
  obtain ⟨u, hfixed, _⟩ := lap_fixed hc
  obtain ⟨z, he, hz, hm⟩ := ambient_from_entry u
  obtain ⟨P, _, hP, hreturn⟩ := travel hz he 27
  rw [Fin.natCast_self, hfixed] at hreturn
  exact ⟨z, hz, hm, P, hP (by norm_num), hreturn.trans he.symm⟩

/- Periodic continuation on all of the real line. -/
lemma period_on_ray {z : ℝ → State} (hz : Solves F₀ z (Ici 0))
    {P : ℝ} (hP : 0 < P) (hclose : z P = z 0) {t : ℝ} (ht : 0 ≤ t) :
    z (t + P) = z t := by
  have h₁ : Solves F₀ z (Icc P (t + P)) := solves_sub hz fun _ hu => hP.le.trans hu.1
  have h₂ : Solves F₀ (fun u => z (u + P)) (Icc 0 t) := by
    simpa only [sub_self, add_sub_cancel_right] using solves_shift h₁ P
  have h₃ : Solves F₀ z (Icc 0 t) := solves_sub hz fun _ hu => hu.1
  exact ivp_unique (fun _ => F0_smooth.contDiffAt) ht h₂ h₃
    (by simpa only [zero_add] using hclose) (right_mem_Icc.mpr ht)

lemma shift_many {z : ℝ → State} {P : ℝ} (hP : 0 < P)
    (hper : ∀ t, 0 ≤ t → z (t + P) = z t) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    z (t + n * P) = z t := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
      hper _ (add_nonneg ht (mul_nonneg (Nat.cast_nonneg n) hP.le)), ih]

/-- Translate strictly into the forward ray. The value is independent
of the translate, so one fixed translate works throughout a neighborhood. -/
lemma entire_periodic {z : ℝ → State} (hz : Solves F₀ z (Ici 0))
    (hm : MapsTo z (Ici 0) tube) {P : ℝ} (hP : 0 < P) (hclose : z P = z 0) :
    ∃ y : ℝ → State, (∀ t, y t ∈ tube) ∧ (∀ t, HasDerivAt y (F₀ (y t)) t) ∧
      Function.Periodic y P := by
  have hper (t : ℝ) (ht : 0 ≤ t) := period_on_ray hz hP hclose ht
  have shifts (t : ℝ) : ∃ n : ℕ, 0 < t + n * P := by
    obtain ⟨n, hn⟩ := exists_nat_gt (-t / P)
    exact ⟨n, by linarith [(div_lt_iff₀ hP).mp hn]⟩
  choose n hn using shifts
  let y := fun t => z (t + n t * P)
  have agree (t : ℝ) (m : ℕ) (h : 0 < t + m * P) : y t = z (t + m * P) := by
    calc
      y t = z (t + n t * P + m * P) := (shift_many hP hper (hn t).le m).symm
      _ = z (t + m * P + n t * P) := by rw [add_right_comm]
      _ = z (t + m * P) := shift_many hP hper h.le (n t)
  refine ⟨y, fun t => hm (hn t).le, ?_, ?_⟩
  · intro t
    have dt := (hasDerivAt_id' t).add_const ((n t : ℝ) * P)
    have dz := (hz _ (hn t).le).hasDerivAt (Ici_mem_nhds (hn t))
    have dy : HasDerivAt (fun s => z (s + n t * P)) (F₀ (y t)) t := by
      simpa only [one_smul, Function.comp_def] using dz.scomp t dt
    refine dy.congr_of_eventuallyEq ?_
    have hpos : ∀ᶠ s in 𝓝 t, 0 < s + n t * P := dt.continuousAt (Ioi_mem_nhds (hn t))
    exact hpos.mono fun s hs => agree s (n t) hs
  · intro t
    rw [agree (t + P) (n t) (by linarith [hn t]), add_right_comm t P]
    exact hper _ (hn t).le

lemma field_ne_zero {x : State} (hx : x ∈ tube) : F₀ x ≠ 0 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨p, hp, rfl⟩ := hi
  intro hzero
  have hpos := (lift_spec (good i) hp).2.1
  rw [lift, hzero, map_zero] at hpos
  exact lt_irrefl (0 : ℝ) hpos

lemma psi_injective : Function.Injective Ψ := by
  intro x y he
  have eqQ : Real.exp x.2.2 / 2 = Real.exp y.2.2 / 2 :=
    congrArg (fun p : State => p.2.2) he
  have hy : x.2.2 = y.2.2 :=
    Real.exp_injective ((div_left_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp eqQ)
  have eqW : Real.exp (g * (x.1 - x.2.2)) = Real.exp (g * (y.1 - y.2.2)) :=
    congrArg (fun p : State => p.2.1) he
  have hg : g ≠ 0 := by norm_num [g]
  have hx : x.1 = y.1 := by
    have hsub := mul_left_cancel₀ hg (Real.exp_injective eqW)
    rw [hy] at hsub
    exact sub_left_inj.mp hsub
  have eqV : (1 + a * x.2.1 - a ^ 2 * Real.exp x.1) / T =
      (1 + a * y.2.1 - a ^ 2 * Real.exp y.1) / T := congrArg Prod.fst he
  have hT : T ≠ 0 := by norm_num [T, a]
  rw [hx, div_left_inj' hT] at eqV
  have hH : x.2.1 = y.2.1 := mul_left_cancel₀ a_pos.ne' (add_left_cancel (sub_left_inj.mp eqV))
  exact Prod.ext hx (Prod.ext hH hy)

lemma nonconstant {y : ℝ → State} (hm : ∀ t, y t ∈ tube)
    (hy : ∀ t, HasDerivAt y (F₀ (y t)) t) :
    ∃ t : ℝ, 0 < t ∧ Ψ (y (a * t)) ≠ Ψ (y (a * 0)) := by
  by_contra! h
  have he : y =ᶠ[𝓝 1] fun _ => y 0 := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs
    have e := psi_injective (h (s / a) (div_pos hs a_pos))
    simpa only [mul_div_cancel₀ _ a_pos.ne', mul_zero] using e
  have hz : HasDerivAt y 0 1 := (hasDerivAt_const (1 : ℝ) (y 0)).congr_of_eventuallyEq he
  exact field_ne_zero (hm 1) ((hy 1).unique hz)

lemma transfer_entire {y : ℝ → State} {P : ℝ} (hP : 0 < P) (hm : ∀ t, y t ∈ tube)
    (hy : ∀ t, HasDerivAt y (F₀ (y t)) t) (hper : Function.Periodic y P) :
    PeriodicWitness := by
  refine ⟨fun t => Ψ (y (a * t)), P / a, div_pos hP a_pos, ?_, ?_, nonconstant hm hy⟩
  · intro t
    constructor
    · have hT : 0 < T := by norm_num [T, a]
      exact ⟨div_pos (Tube.all_safe (hm (a * t))).1 hT,
        Real.exp_pos _, div_pos (Real.exp_pos _) (by norm_num)⟩
    · have hΨ : Differentiable ℝ Ψ := by unfold Ψ; fun_prop
      have hd := (hΨ (y (a * t))).hasFDerivAt.comp_hasDerivAt (a * t) (hy (a * t))
      have hc := hd.scomp t (hasDerivAt_const_mul a)
      rw [transfer_identity] at hc
      exact hc
  · intro t
    change Ψ (y (a * (t + P / a))) = Ψ (y (a * t))
    rw [mul_add, mul_div_cancel₀ _ a_pos.ne', hper (a * t)]

end
end OrbitFlow

theorem periodic_of_contracting
    (hc : ∀ i : Fin 27, ∃ c : ℝ, ChartContracts (Tube.chart (Tube.row i)) Tube.r.val Tube.w.val c) :
    PeriodicWitness := by
  obtain ⟨z, hz, hm, P, hP, hclose⟩ := OrbitFlow.closed_return hc
  obtain ⟨y, hy, hd, hper⟩ := OrbitFlow.entire_periodic hz hm hP hclose
  exact OrbitFlow.transfer_entire hP hy hd hper

end Bio.prion_general_incidence_global_stability

/-! ## The statement -/

namespace Bio.prion_general_incidence_global_stability

/-- At the witness parameters there is a non-constant periodic solution, with ordinary derivatives at
every real time. -/
theorem periodic_witness : PeriodicWitness :=
  periodic_of_contracting all_contract

/-- The statement holds through its second branch: admissible parameters with a periodic orbit. -/
theorem proof : type_of% @statement := by
  refine Or.inr ?_
  obtain ⟨x, T, hT, hx, hper, t, ht, hne⟩ := periodic_witness
  exact ⟨1, 1/8192, 1/16384, 1, 512, 1, 1/640, 0, admissible_witness,
    x, T, hT, fun s _ => ⟨(hx s).1, (hx s).2.hasDerivWithinAt⟩, hper, t, ht, hne⟩

end Bio.prion_general_incidence_global_stability

namespace PR78

open Bio.prion_general_incidence_global_stability

/-- At each time s, the values along s + n * P form a constant sequence. -/
private theorem eq_limit_of_periodic {x : ℝ → State} {P : ℝ} {L : State}
    (hP : 0 < P) (hper : Function.Periodic x P)
    (hlim : Tendsto x atTop (nhds L)) (s : ℝ) : x s = L := by
  have hseq : Tendsto (fun n : ℕ => s + n * P) atTop atTop :=
    tendsto_atTop_add_const_left _ s (Tendsto.atTop_mul_const hP tendsto_natCast_atTop_atTop)
  exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (hlim.comp hseq)
    (Eventually.of_forall fun n => (hper.nat_mul n s).symm)

theorem pr78_statement_false : ¬ (
    ∀ (γ p τ ω Mp δ μ lam : ℝ), 0 < γ → 0 ≤ p → 0 < τ → 0 ≤ ω → 0 < Mp →
      0 < δ → 0 < μ → 0 < lam → 1 < lam * τ / (δ * μ) →
      ∀ V W Q : ℝ → ℝ,
        (∀ t, HasDerivAt V
          (lam - V t * (δ + (τ / (1 + ω * Mp * ((W t) ^ ((1 / γ) * p) * Q t))) *
            (W t) ^ (1 / γ) * Q t)) t) →
        (∀ t, HasDerivAt W
          (γ * W t * ((τ / (1 + ω * Mp * ((W t) ^ ((1 / γ) * p) * Q t))) * V t -
            μ * W t)) t) →
        (∀ t, HasDerivAt Q (μ * Q t * (W t - 1)) t) →
        (∀ t, 0 ≤ t → 0 < V t ∧ 0 < W t ∧ 0 < Q t) →
        Filter.Tendsto (fun t => (V t, W t, Q t)) Filter.atTop
          (nhds ((μ + lam * ω * Mp) / (τ + δ * ω * Mp), 1,
            ((lam * τ / (δ * μ) - 1) / (τ / δ + ω * Mp))))) := by
  intro h
  obtain ⟨x, P, hP, hx, hper, t, _, hne⟩ := periodic_witness
  have hd (s : ℝ) := (hx s).2
  simp only [field, incidence] at hd
  have proj (s : ℝ) := hasFDerivAt_id (𝕜 := ℝ) (x s)
  have hlim : Tendsto x atTop (nhds (endemic 1 (1/8192) (1/16384) 1 512 1)) := by
    refine h (1/640) 0 (1/8192) 512 1 (1/16384) 1 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (fun s => (x s).1) (fun s => (x s).2.1) (fun s => (x s).2.2)
      (fun s => (proj s).fst.comp_hasDerivAt s (hd s))
      (fun s => (proj s).snd.fst.comp_hasDerivAt s (hd s))
      (fun s => (proj s).snd.snd.comp_hasDerivAt s (hd s))
      (fun s _ => (hx s).1) <;> norm_num
  have heq := eq_limit_of_periodic hP hper hlim
  exact hne ((heq t).trans (heq 0).symm)

end PR78
