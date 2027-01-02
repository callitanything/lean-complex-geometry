module

public import ComplexGeometry.Analysis.Hypersurface.Path.VanishingPaths
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import ComplexGeometry.Analysis.Hypersurface.Path.AnalyticTrace

/-!
# A direction with isolated intersection and paths avoiding a hypersurface
-/

public section

open Set Filter Metric
open scoped Topology unitInterval

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x y : E} {r : ℝ}
  {f : E → ℂ}

private theorem mem_ball_on_line (hy : y ∈ ball x r)
    {z : ℂ} (hz : z ∈ closedBall 0 1) : x + z • (y - x) ∈ ball x r := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
  rw [mem_closedBall, dist_zero_right] at hz
  rw [mem_ball, dist_eq_norm] at hy
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans_lt hy

theorem eventually_ne_zero_on_line (ha : AnalyticOnNhd ℂ f (ball x r))
    (hy : y ∈ ball x r) (hn : f y ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), f (x + z • (y - x)) ≠ 0 := by
  let l : ℂ → E := fun z ↦ x + z • (y - x)
  have hh : AnalyticOnNhd ℂ (f ∘ l) (closedBall 0 1) := fun z hz ↦
    (ha _ (mem_ball_on_line hy hz)).comp_of_eq
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
  apply ((hh 0 (mem_closedBall_self zero_le_one)).eventually_eq_zero_or_eventually_ne_zero
    ).resolve_left
  intro h
  have he := hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_closedBall _ _).isPreconnected (mem_closedBall_self zero_le_one) h
    (show (1 : ℂ) ∈ closedBall 0 1 by simp)
  exact hn (by simpa [l] using he)

/-- Split off any chosen nonzero direction as the last coordinate. -/
theorem exists_prod_equiv_of_ne_zero [FiniteDimensional ℂ E] {v : E} (hv : v ≠ 0) :
    ∃ (P : Submodule ℂ E) (e : (P × ℂ) ≃L[ℂ] E),
      Module.finrank ℂ P < Module.finrank ℂ E ∧ ∀ z, e (0,z) = z • v := by
  obtain ⟨L,hL⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let P := LinearMap.ker L
  have hn : P ≠ ⊤ := by
    intro he
    have : v ∈ P := by rw [he]; trivial
    exact one_ne_zero (hL.symm.trans this)
  let e : (P × ℂ) ≃ₗ[ℂ] E :=
    { toFun q := q.1.val + q.2 • v
      invFun y := (⟨y - L y • v, by simp [P, hL]⟩, L y)
      map_add' a b := by simp [add_smul]; abel
      map_smul' a b := by simp [smul_add, mul_smul]
      left_inv q := by
        have h : L q.1.val = 0 := q.1.property
        apply Prod.ext
        · apply Subtype.ext
          simp [h, hL]
        · simp [h, hL]
      right_inv y := by simp }
  exact ⟨P, e.toContinuousLinearEquiv, Submodule.finrank_lt hn, fun z ↦ by
    change (0 : E) + z • v = _
    exact zero_add _⟩

/-- A nonzero analytic germ vanishing at the center admits a vertical
coordinate with an isolated zero on the central line. -/
theorem exists_isolated_direction [FiniteDimensional ℂ E] (ha : AnalyticAt ℂ f x)
    (hx : f x = 0) (hn : ¬ f =ᶠ[𝓝 x] 0) :
    ∃ (P : Submodule ℂ E) (e : (P × ℂ) ≃L[ℂ] E),
      Module.finrank ℂ P < Module.finrank ℂ E ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), f (x + e (0,z)) ≠ 0 := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
  obtain ⟨y,hy,hny⟩ : ∃ y ∈ ball x r, f y ≠ 0 := by
    by_contra! h
    exact hn (Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, ball_mem_nhds _ hr, h⟩)
  have hv : y - x ≠ 0 := sub_ne_zero.mpr fun he ↦ hny (he.symm ▸ hx)
  obtain ⟨P,e,hP,he⟩ := exists_prod_equiv_of_ne_zero hv
  refine ⟨P,e,hP, ?_⟩
  filter_upwards [eventually_ne_zero_on_line (fun _ hz ↦ hh hz) hy hny] with z hz
  rwa [he]

/-- The initial point may lie on the hypersurface. The rest of the
path avoids it, provided the terminal point does. -/
theorem exists_path_avoiding_zeros (ha : AnalyticOnNhd ℂ f (ball x r))
    (hy : y ∈ ball x r) (hn : f y ≠ 0) :
    ∃ γ : Path x y, (∀ t, γ t ∈ ball x r) ∧ ∀ t, t ≠ 0 → f (γ t) ≠ 0 := by
  have hh : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ closedBall 0 1 ∧
      (z ≠ 0 → f (x + z • (y - x)) ≠ 0) :=
    (eventually_mem_set.mpr (closedBall_mem_nhds _ zero_lt_one)).and
      (eventually_nhdsWithin_iff.mp (eventually_ne_zero_on_line ha hy hn))
  obtain ⟨δ,hδ,hs⟩ := nhds_basis_closedBall.mem_iff.mp hh
  let u := fun t : I ↦ ((t.val * δ : ℝ) : ℂ)
  have hu (t : I) : u t ∈ closedBall (0 : ℂ) δ := by
    simp only [u, mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg t.property.1 hδ.le)]
    exact mul_le_of_le_one_left hδ.le t.property.2
  let G := fun t : I ↦ x + u t • (y - x)
  have hg (t : I) : G t ∈ ball x r := mem_ball_on_line hy (hs (hu t)).1
  have hne (t : I) (ht : t ≠ 0) : f (G t) ≠ 0 :=
    (hs (hu t)).2 (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (unitInterval.coe_ne_zero.mpr ht) hδ.ne'))
  let γ : Path x (G 1) := ⟨⟨G, by unfold G u; fun_prop⟩, by simp [G,u], rfl⟩
  have hc := isPathConnected_ne_zero_of_analytic_convex isOpen_ball (convex_ball x r)
    ha ⟨y,hy,hn⟩
  have hj := hc.joinedIn (G 1) ⟨hg 1, hne 1 one_ne_zero⟩ y ⟨hy,hn⟩
  refine ⟨γ.trans hj.somePath, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [Path.trans_apply]
    split
    · exact hg _
    · exact (hj.somePath_mem _).1
  rw [Path.trans_apply]
  split
  · apply hne
    exact unitInterval.coe_ne_zero.mp (mul_ne_zero (by norm_num) (unitInterval.coe_ne_zero.mpr ht))
  exact (hj.somePath_mem _).2

/-- It suffices to handle points on each proper hypersurface germ.
For the remaining points one path avoiding the zero set of a product
simultaneously avoids every nontrivial equation. -/
theorem hasVanishingPathsAt_of_hypersurfaces {ι : Type*} [Finite ι] {G : ι → E → ℂ}
    (hG : ∀ i, AnalyticAt ℂ (G i) x)
    (hh : ∀ i, G i x = 0 → (¬ G i =ᶠ[𝓝 x] 0) →
      ∀ V ∈ 𝓝 x, ∀ᶠ y in 𝓝 x, G i y = 0 → JoinedPreservingZeros G V x y) :
    HasVanishingPathsAt G x := by
  classical
  intro V hv
  let : Fintype ι := Fintype.ofFinite ι
  let s := Finset.univ.filter (fun i ↦ ¬ G i =ᶠ[𝓝 x] 0)
  have hs (i) : i ∈ s ↔ ¬ G i =ᶠ[𝓝 x] 0 := by simp [s]
  have he : ∀ᶠ y in 𝓝 x, ∀ i, i ∈ s → G i y = 0 → JoinedPreservingZeros G V x y := by
    refine eventually_all.mpr fun i ↦ ?_
    by_cases hi : i ∈ s
    · by_cases hx : G i x = 0
      · exact (hh i hx ((hs i).mp hi) V hv).mono (fun _ h _ ↦ h)
      exact ((hG i).continuousAt.eventually_ne hx).mono (fun _ h _ h' ↦ (h h').elim)
    exact Eventually.of_forall fun _ h ↦ (hi h).elim
  have htriv : ∀ᶠ y in 𝓝 x, ∀ i, i ∉ s → G i y = 0 := by
    refine eventually_all.mpr fun i ↦ ?_
    by_cases hi : i ∈ s
    · exact Eventually.of_forall fun _ h ↦ (h hi).elim
    have hz : G i =ᶠ[𝓝 x] 0 := of_not_not fun h ↦ hi ((hs i).mpr h)
    exact hz.mono fun _ h _ ↦ h
  let f := fun y ↦ ∏ i ∈ s, G i y
  have hf : AnalyticAt ℂ f x := s.analyticAt_fun_prod (fun i _ ↦ hG i)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hv (htriv.and hf.eventually_analyticAt))
  filter_upwards [ball_mem_nhds _ hr, he] with y hy hey
  by_cases h : ∃ i ∈ s, G i y = 0
  · obtain ⟨i, hi, hz⟩ := h
    exact hey i hi hz
  push Not at h
  have hn : f y ≠ 0 := Finset.prod_ne_zero_iff.mpr h
  obtain ⟨γ, hγ, hnγ⟩ := exists_path_avoiding_zeros (fun _ hz ↦ (hsub hz).2.2) hy hn
  refine ⟨γ, fun t ↦ (hsub (hγ t)).1, fun t ht i ↦ ?_⟩
  by_cases hi : i ∈ s
  · have hn' : G i (γ t) ≠ 0 := Finset.prod_ne_zero_iff.mp (hnγ t ht) i hi
    exact iff_of_false hn' (h i hi)
  exact iff_of_true ((hsub (hγ t)).2.1 i hi) ((hsub hy).2.1 i hi)

end ComplexGeometry
