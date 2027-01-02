module

public import ComplexGeometry.Curve.Branch.OrdinaryDoublePoint
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-! # Incompatibility of local curve models -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace
open scoped Topology ContDiff Manifold
open IsManifold
namespace ComplexGeometry

private theorem tendsto_smul_ne_zero (v : ℂ × ℂ) :
    Tendsto (fun t : ℂ ↦ t • v) (𝓝[≠] 0) (𝓝 (0 : ℂ × ℂ)) := by
  have hcont : Continuous (fun t : ℂ ↦ t • v) := continuous_id.smul continuous_const
  have ht : Tendsto (fun t : ℂ ↦ t • v) (𝓝 0) (𝓝 (0 : ℂ × ℂ)) := by
    simpa using hcont.tendsto (0 : ℂ)
  exact ht.mono_left nhdsWithin_le_nhds

private theorem line_slope_tendsto (F : ℂ × ℂ → ℂ × ℂ)
    (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (hD : HasFDerivAt F L 0) (hF0 : F 0 = 0)
    (v : ℂ × ℂ) : Tendsto (fun t : ℂ ↦ t⁻¹ • F (t • v)) (𝓝[≠] 0) (𝓝 (L v)) := by
  simpa [hF0] using (hD.hasLineDerivAt v).tendsto_slope_zero

private theorem line_image_tendsto (F : ℂ × ℂ → ℂ × ℂ)
    (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (hD : HasFDerivAt F L 0) (hF0 : F 0 = 0)
    (v : ℂ × ℂ) : Tendsto (fun t : ℂ ↦ (F (t • v)).1) (𝓝[≠] 0) (𝓝 0) := by
  have hF : Tendsto (fun t : ℂ ↦ F (t • v)) (𝓝[≠] 0) (𝓝 (0 : ℂ × ℂ)) := by
    simpa only [Function.comp_def,hF0] using hD.continuousAt.tendsto.comp (tendsto_smul_ne_zero v)
  exact (continuous_fst.tendsto (0 : ℂ × ℂ)).comp hF

private theorem not_surjective_of_basis_vanishes
    (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (π : (ℂ × ℂ) →L[ℂ] ℂ)
    (z : ℂ × ℂ) (hz : π z ≠ 0)
    (h1 : π (L (1,0)) = 0) (h2 : π (L (0,1)) = 0) : ¬ Surjective L := by
  have hall (v : ℂ × ℂ) : π (L v) = 0 := by
    have hv : v = v.1 • (1,0) + v.2 • (0,1) := by ext <;> simp
    rw [hv,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
    simp [h1,h2]
  intro hs
  obtain ⟨v,rfl⟩ := hs z
  exact hz (hall v)

/-- Every axis direction is sent to the common tangent line when a
local differentiable map sends the two axes into a tacnode. -/
private theorem tacnode_tangent_direction (F : ℂ × ℂ → ℂ × ℂ)
    (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (hD : HasFDerivAt F L 0) (hF0 : F 0 = 0)
    (hcurve : ∀ᶠ z in 𝓝 0, (z.1 = 0 ∨ z.2 = 0) →
      (F z).2 = 0 ∨ (F z).2 = (F z).1 ^ 2)
    (v : ℂ × ℂ) (hv : v.1 = 0 ∨ v.2 = 0) : (L v).2 = 0 := by
  let T : ℂ → ℂ × ℂ := fun t ↦ t⁻¹ • F (t • v)
  have hT : Tendsto T (𝓝[≠] 0) (𝓝 (L v)) := by
    exact line_slope_tendsto F L hD hF0 v
  have hvT := tendsto_smul_ne_zero v
  have hF := line_image_tendsto F L hD hF0 v
  have hzero : ∀ᶠ t : ℂ in 𝓝[≠] 0,
      (T t).2 * ((T t).2 - (T t).1 * (F (t • v)).1) = 0 := by
    have hnear : ∀ᶠ t : ℂ in 𝓝[≠] 0, (t • v).1 = 0 ∨ (t • v).2 = 0 →
        (F (t • v)).2 = 0 ∨ (F (t • v)).2 = (F (t • v)).1 ^ 2 := by
      exact hvT.eventually hcurve
    filter_upwards [hnear] with t ht
    have haxis : (t • v).1 = 0 ∨ (t • v).2 = 0 := by
      rcases hv with hv | hv <;> simp [hv]
    rcases ht haxis with h1 | h2
    · simp [T,h1]
    · simp only [T,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      rw [h2]
      ring
  have hlim : Tendsto (fun t : ℂ ↦ (T t).2 * ((T t).2 - (T t).1 * (F (t • v)).1))
      (𝓝[≠] 0) (𝓝 ((L v).2 * ((L v).2 - (L v).1 * 0))) :=
    (continuous_snd.tendsto _ |>.comp hT).mul
      ((continuous_snd.tendsto _ |>.comp hT).sub ((continuous_fst.tendsto _ |>.comp hT).mul hF))
  have heq := tendsto_nhds_unique (hlim.congr' hzero) tendsto_const_nhds
  have hsquare : (L v).2 ^ 2 = 0 := by simpa [pow_two] using heq.symm
  exact (mul_self_eq_zero).mp (by simpa [pow_two] using hsquare)

/-- No local diffeomorphism maps the union of two axes into a tacnode germ. -/
private theorem not_surjective_of_axes_into_tacnode (F : ℂ × ℂ → ℂ × ℂ)
    (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (hD : HasFDerivAt F L 0) (hF0 : F 0 = 0)
    (hcurve : ∀ᶠ z in 𝓝 0, (z.1 = 0 ∨ z.2 = 0) →
      (F z).2 = 0 ∨ (F z).2 = (F z).1 ^ 2) : ¬ Surjective L := by
  have h1 : (L (1,0)).2 = 0 := tacnode_tangent_direction F L hD hF0 hcurve (1,0) (by simp)
  have h2 : (L (0,1)).2 = 0 := tacnode_tangent_direction F L hD hF0 hcurve (0,1) (by simp)
  exact not_surjective_of_basis_vanishes L (ContinuousLinearMap.snd ℂ ℂ ℂ)
    (0,1) (by simp) h1 h2

/-- A direction on an axis maps to the tangent line of a cusp. -/
private theorem cusp_tangent_direction (F : ℂ × ℂ → ℂ × ℂ)
    (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (hD : HasFDerivAt F L 0) (hF0 : F 0 = 0)
    (hcurve : ∀ᶠ z in 𝓝 0, (z.1 = 0 ∨ z.2 = 0) → (F z).2 ^ 2 = (F z).1 ^ 3)
    (v : ℂ × ℂ) (hv : v.1 = 0 ∨ v.2 = 0) : (L v).2 = 0 := by
  let T : ℂ → ℂ × ℂ := fun t ↦ t⁻¹ • F (t • v)
  have hT : Tendsto T (𝓝[≠] 0) (𝓝 (L v)) := line_slope_tendsto F L hD hF0 v
  have hF := line_image_tendsto F L hD hF0 v
  have hzero : ∀ᶠ t : ℂ in 𝓝[≠] 0,
      (T t).2 ^ 2 - (F (t • v)).1 * (T t).1 ^ 2 = 0 := by
    filter_upwards [(tendsto_smul_ne_zero v).eventually hcurve] with t ht
    have haxis : (t • v).1 = 0 ∨ (t • v).2 = 0 := by
      rcases hv with hv | hv <;> simp [hv]
    have he := ht haxis
    simp only [T,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination t⁻¹ ^ 2 * he
  have hlim : Tendsto (fun t : ℂ ↦ (T t).2 ^ 2 - (F (t • v)).1 * (T t).1 ^ 2)
      (𝓝[≠] 0) (𝓝 ((L v).2 ^ 2 - 0 * (L v).1 ^ 2)) :=
    ((continuous_snd.tendsto _ |>.comp hT).pow 2).sub
      (hF.mul ((continuous_fst.tendsto _ |>.comp hT).pow 2))
  have heq := tendsto_nhds_unique (hlim.congr' hzero) tendsto_const_nhds
  have hsquare : (L v).2 ^ 2 = 0 := by simpa using heq
  exact (mul_self_eq_zero).mp (by simpa [pow_two] using hsquare)

/-- No local diffeomorphism maps the union of two axes into a cusp germ. -/
private theorem not_surjective_of_axes_into_cusp (F : ℂ × ℂ → ℂ × ℂ)
    (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (hD : HasFDerivAt F L 0) (hF0 : F 0 = 0)
    (hcurve : ∀ᶠ z in 𝓝 0, (z.1 = 0 ∨ z.2 = 0) → (F z).2 ^ 2 = (F z).1 ^ 3) :
    ¬ Surjective L := by
  have h1 : (L (1,0)).2 = 0 := cusp_tangent_direction F L hD hF0 hcurve (1,0) (by simp)
  have h2 : (L (0,1)).2 = 0 := cusp_tangent_direction F L hD hF0 hcurve (0,1) (by simp)
  exact not_surjective_of_basis_vanishes L (ContinuousLinearMap.snd ℂ ℂ ℂ)
    (0,1) (by simp) h1 h2

/-- A line sent into the union of the coordinate axes has tangent in an axis. -/
private theorem node_tangent_direction (F : ℂ × ℂ → ℂ × ℂ)
    (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (hD : HasFDerivAt F L 0) (hF0 : F 0 = 0)
    (hcurve : ∀ᶠ z in 𝓝 0, (z.1 = 0 ∨ z.2 = 0 ∨ z.2 = z.1) →
      (F z).1 = 0 ∨ (F z).2 = 0)
    (v : ℂ × ℂ) (hv : v.1 = 0 ∨ v.2 = 0 ∨ v.2 = v.1) :
    (L v).1 = 0 ∨ (L v).2 = 0 := by
  let T : ℂ → ℂ × ℂ := fun t ↦ t⁻¹ • F (t • v)
  have hT : Tendsto T (𝓝[≠] 0) (𝓝 (L v)) := by
    exact line_slope_tendsto F L hD hF0 v
  have hzero : ∀ᶠ t : ℂ in 𝓝[≠] 0, (T t).1 * (T t).2 = 0 := by
    filter_upwards [(tendsto_smul_ne_zero v).eventually hcurve] with t ht
    have hv' : (t • v).1 = 0 ∨ (t • v).2 = 0 ∨ (t • v).2 = (t • v).1 := by
      rcases hv with hv | hv | hv <;> simp [hv]
    rcases ht hv' with hh | hh <;> simp [T,hh]
  have hlim : Tendsto (fun t : ℂ ↦ (T t).1 * (T t).2)
      (𝓝[≠] 0) (𝓝 ((L v).1 * (L v).2)) :=
    (continuous_fst.tendsto _ |>.comp hT).mul (continuous_snd.tendsto _ |>.comp hT)
  have heq := tendsto_nhds_unique (hlim.congr' hzero) tendsto_const_nhds
  exact mul_eq_zero.mp heq

/-- Three distinct tangent lines cannot be sent into two axes by an invertible map. -/
private theorem not_bijective_of_three_lines_into_axes (F : ℂ × ℂ → ℂ × ℂ)
    (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (hD : HasFDerivAt F L 0) (hF0 : F 0 = 0)
    (hcurve : ∀ᶠ z in 𝓝 0, (z.1 = 0 ∨ z.2 = 0 ∨ z.2 = z.1) →
      (F z).1 = 0 ∨ (F z).2 = 0) : ¬ Bijective L := by
  intro ⟨hinj,hsur⟩
  have h1 := node_tangent_direction F L hD hF0 hcurve (1,0) (by simp)
  have h2 := node_tangent_direction F L hD hF0 hcurve (0,1) (by simp)
  have h3 := node_tangent_direction F L hD hF0 hcurve (1,1) (by simp)
  have hsum : L (1,1) = L (1,0) + L (0,1) := by
    rw [← map_add]
    congr 1
    ext <;> simp
  rw [hsum] at h3
  simp only [Prod.fst_add,Prod.snd_add] at h3
  have hn1 : L (1,0) ≠ 0 := by
    intro hh
    have he := hinj (hh.trans (map_zero L).symm)
    norm_num at he
  have hn2 : L (0,1) ≠ 0 := by
    intro hh
    have he := hinj (hh.trans (map_zero L).symm)
    norm_num at he
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact not_surjective_of_basis_vanishes L (ContinuousLinearMap.fst ℂ ℂ ℂ)
      (1,0) (by simp) h1 h2 hsur
  · rcases h3 with h3 | h3
    · apply hn2
      apply Prod.ext <;> simp_all
    · apply hn1
      apply Prod.ext <;> simp_all
  · rcases h3 with h3 | h3
    · apply hn1
      apply Prod.ext <;> simp_all
    · apply hn2
      apply Prod.ext <;> simp_all
  · exact not_surjective_of_basis_vanishes L (ContinuousLinearMap.snd ℂ ℂ ℂ)
      (0,1) (by simp) h1 h2 hsur

/-- Transport two local descriptions of the same set through a local coordinate change. -/
private theorem local_coordinate_transport {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {S : Set X} {x : X}
    {u q : X → ℂ × ℂ} {A C : ℂ × ℂ → Prop}
    (hu : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ u x) (hu0 : u x = 0)
    (hnode : ∀ᶠ y in 𝓝 x, y ∈ S ↔ A (u y))
    (hq : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q x) (hq0 : q x = 0)
    (htac : ∀ᶠ y in 𝓝 x, y ∈ S ↔ C (q y)) :
    ∃ F : ℂ × ℂ → ℂ × ℂ,
      IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ F 0 ∧ F 0 = 0 ∧
      ∀ᶠ z in 𝓝 0, A z ↔ C (F z) := by
  have huinv0 : hu.localInverse 0 = x := by
    simpa [hu0] using hu.localInverse_left_inv hu.localInverse_mem_target
  have hInv : IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ hu.localInverse 0 := by
    simpa [hu0] using hu.localInverse_isLocalDiffeomorphAt
  have hq' : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q (hu.localInverse 0) := by
    simpa [huinv0] using hq
  let F : ℂ × ℂ → ℂ × ℂ := q ∘ hu.localInverse
  have hF : IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ F 0 :=
    hInv.comp 𝓘(ℂ,ℂ × ℂ) (ℂ × ℂ) hq'
  have hF0 : F 0 = 0 := by simp [F,huinv0,hq0]
  have hcont : Tendsto hu.localInverse (𝓝 0) (𝓝 x) := by
    simpa [huinv0] using hInv.contMDiffAt.continuousAt.tendsto
  have hsource : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), z ∈ hu.localInverse.source := by
    simpa [hu0] using hu.localInverse.open_source.mem_nhds hu.localInverse_mem_source
  refine ⟨F,hF,hF0,?_⟩
  filter_upwards [hcont.eventually (hnode.and htac),hsource] with z ⟨hn,ht⟩ hz
  have hright := hu.localInverse_right_inv hz
  change A z ↔ C (q (hu.localInverse z))
  rw [← ht,hn,hright]

private theorem local_diffeomorph_derivative (F : ℂ × ℂ → ℂ × ℂ)
    (hF : IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ F 0) :
    HasFDerivAt F (fderiv ℂ F 0) 0 ∧ Bijective (fderiv ℂ F 0) := by
  constructor
  · exact ((contMDiffAt_iff_contDiffAt.mp hF.contMDiffAt).differentiableAt (by simp)).hasFDerivAt
  · have hh := (hF.mfderivToContinuousLinearEquiv (by simp)).bijective
    change Bijective (mfderiv 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) F 0) at hh
    rw [mfderiv_eq_fderiv] at hh
    exact hh

/-- A tacnode germ cannot also be an ordinary node. -/
theorem not_node_of_tacnode {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {S : Set X} {x : X}
    {q : X → ℂ × ℂ} (hq : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q x)
    (hq0 : q x = 0)
    (htac : ∀ᶠ y in 𝓝 x, y ∈ S ↔ (q y).2 = 0 ∨ (q y).2 = (q y).1 ^ 2) :
    ¬IsOrdinaryDoublePointAt E S x := by
  rintro ⟨u,hu,hu0,hnode⟩
  obtain ⟨F,hF,hF0,hiff⟩ := local_coordinate_transport (S := S)
    (A := fun z ↦ z.1 = 0 ∨ z.2 = 0)
    (C := fun z ↦ z.2 = 0 ∨ z.2 = z.1 ^ 2) hu hu0 hnode hq hq0 htac
  obtain ⟨hD,hbij⟩ := local_diffeomorph_derivative F hF
  have hcurve : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), (z.1 = 0 ∨ z.2 = 0) →
      (F z).2 = 0 ∨ (F z).2 = (F z).1 ^ 2 := hiff.mono fun _ hh ↦ hh.mp
  exact not_surjective_of_axes_into_tacnode F _ hD hF0 hcurve hbij.2

/-- A triple crossing germ cannot also be an ordinary node. -/
theorem not_node_of_three_lines {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {S : Set X} {x : X}
    {q : X → ℂ × ℂ} (hq : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q x)
    (hq0 : q x = 0)
    (htriple : ∀ᶠ y in 𝓝 x, y ∈ S ↔
      (q y).1 = 0 ∨ (q y).2 = 0 ∨ (q y).2 = (q y).1) :
    ¬IsOrdinaryDoublePointAt E S x := by
  rintro ⟨u,hu,hu0,hnode⟩
  obtain ⟨F,hF,hF0,hiff⟩ := local_coordinate_transport (S := S)
    (A := fun z ↦ z.1 = 0 ∨ z.2 = 0 ∨ z.2 = z.1)
    (C := fun z ↦ z.1 = 0 ∨ z.2 = 0) hq hq0 htriple hu hu0 hnode
  obtain ⟨hD,hbij⟩ := local_diffeomorph_derivative F hF
  have hcurve : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), (z.1 = 0 ∨ z.2 = 0 ∨ z.2 = z.1) →
      (F z).1 = 0 ∨ (F z).2 = 0 := hiff.mono fun _ hh ↦ hh.mp
  exact not_bijective_of_three_lines_into_axes F _ hD hF0 hcurve hbij

/-- A cusp germ cannot also be an ordinary node. -/
theorem not_node_of_cusp_equation {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {S : Set X} {x : X}
    {q : X → ℂ × ℂ} (hq : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q x)
    (hq0 : q x = 0)
    (hcusp : ∀ᶠ y in 𝓝 x, y ∈ S ↔ (q y).2 ^ 2 = (q y).1 ^ 3) :
    ¬IsOrdinaryDoublePointAt E S x := by
  rintro ⟨u,hu,hu0,hnode⟩
  obtain ⟨F,hF,hF0,hiff⟩ := local_coordinate_transport (S := S)
    (A := fun z ↦ z.1 = 0 ∨ z.2 = 0)
    (C := fun z ↦ z.2 ^ 2 = z.1 ^ 3) hu hu0 hnode hq hq0 hcusp
  obtain ⟨hD,hbij⟩ := local_diffeomorph_derivative F hF
  have hcurve : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), (z.1 = 0 ∨ z.2 = 0) →
      (F z).2 ^ 2 = (F z).1 ^ 3 := hiff.mono fun _ hh ↦ hh.mp
  exact not_surjective_of_axes_into_cusp F _ hD hF0 hcurve hbij.2

end ComplexGeometry
