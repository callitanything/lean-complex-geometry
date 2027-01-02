module

import ComplexGeometry.Surface.Normalization.Branch.DefectOneCoordinates
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Curve.Normalization.LocalDefect
import ComplexGeometry.AnalyticSet.Meridian.Local.TransverseParameter
import ComplexGeometry.Surface.Normalization.DeltaInvariant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-! # The local cusp equation at a defect-one point -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open Module holomorphicGerms LineCocycle

/-- Every point on the standard cusp has a parameter, whose squared norm
is the norm of its first coordinate. -/
theorem exists_cusp_parameter (u v : ℂ) (h : v ^ 2 = u ^ 3) :
    ∃ t : ℂ, t ^ 2 = u ∧ t ^ 3 = v ∧ ‖t‖ ^ 2 = ‖u‖ := by
  by_cases hu : u = 0
  · subst u
    have hv : v = 0 := by simpa using h
    subst v
    exact ⟨0,by simp,by simp,by simp⟩
  · let t := v / u
    have h2 : t ^ 2 = u := by
      dsimp [t]
      field_simp
      linear_combination h
    have h3 : t ^ 3 = v := by
      dsimp [t]
      field_simp
      linear_combination v * h
    exact ⟨t,h2,h3,by simpa [norm_pow] using congrArg norm h2⟩

/-- A reduced set has a standard cusp at a point if local holomorphic
coordinates identify its germ with the equation $v^2 = u^3$. -/
def IsOrdinaryCuspAt (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] (S : Set X) (x : X) : Prop :=
  ∃ u : X → ℂ × ℂ, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ u x ∧
    u x = 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ S ↔ (u y).2 ^ 2 = (u y).1 ^ 3

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space X] [T2Space B]
  {S : Set X} {i : B → X}

namespace IsCurveNormalization

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [T2Space B] in
/-- Square and cube coordinates identify the support with the standard cusp germ. -/
theorem cusp_equation_of_square_cube (h : IsCurveNormalization E S i)
    (x : X) (b : B) (hb : i b = x) (hc : Nat.card ↥(i ⁻¹' {x}) = 1)
    {f g : X → ℂ} (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hf0 : f x = 0)
    (hp : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (fun y ↦ (f y,g y)) x)
    (hef : f ∘ i =ᶠ[𝓝 b] fun z ↦ curveParameter b z ^ 2)
    (heg : g ∘ i =ᶠ[𝓝 b] fun z ↦ curveParameter b z ^ 3) :
    ∀ᶠ y in 𝓝 x, y ∈ S ↔ g y ^ 2 = f y ^ 3 := by
  classical
  let : Subsingleton ↥(i ⁻¹' {x}) := (Nat.card_eq_one_iff_unique.mp hc).1
  have hv : ∀ c ∈ i ⁻¹' {x}, ∀ᶠ z in 𝓝 c, g (i z) ^ 2 = f (i z) ^ 3 := by
    intro c hc'
    have hcb : c = b := congrArg Subtype.val
      (Subsingleton.elim (⟨c,hc'⟩ : ↥(i ⁻¹' {x})) ⟨b,hb⟩)
    subst c
    filter_upwards [hef,heg] with z hfz hgz
    change f (i z) = _ at hfz
    change g (i z) = _ at hgz
    rw [hfz,hgz]
    ring
  have hforward : ∀ᶠ y in 𝓝 x, y ∈ S → g y ^ 2 = f y ^ 3 := by
    filter_upwards [h.proper.isClosedMap.eventually_nhds_fiber x hv] with y hy hys
    obtain ⟨c,rfl⟩ : y ∈ range i := h.range_eq.symm ▸ hys
    exact hy c rfl
  let U := hp.localInverse.target
  have hu : U ∈ 𝓝 x := hp.localInverse.open_target.mem_nhds hp.localInverse_mem_target
  obtain ⟨j,hj,hj',he⟩ := exists_curveParameter_inverse b
  have ht : Tendsto j (𝓝 0) (𝓝 b) := hj ▸ hj'.continuousAt
  have hi : Tendsto i (𝓝 b) (𝓝 x) := hb ▸ (h.holomorphic b).continuousAt
  have hs : ∀ᶠ z in 𝓝 b, i z ∈ U ∧ f (i z) = curveParameter b z ^ 2 ∧
      g (i z) = curveParameter b z ^ 3 :=
    (show ∀ᶠ z in 𝓝 b, i z ∈ U from hi hu).and (hef.and heg)
  have hnear : ∀ᶠ t : ℂ in 𝓝 0, curveParameter b (j t) = t ∧
      i (j t) ∈ U ∧ f (i (j t)) = curveParameter b (j t) ^ 2 ∧
      g (i (j t)) = curveParameter b (j t) ^ 3 := he.and (ht.eventually hs)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hsmall : ∀ᶠ y in 𝓝 x, ‖f y‖ < ε ^ 2 := by
    have hh : Metric.ball (0 : ℂ) (ε ^ 2) ∈ 𝓝 (f x) := by
      rw [hf0]
      exact Metric.ball_mem_nhds _ (sq_pos_of_pos hε)
    filter_upwards [hf.continuousAt hh] with y hy
    simpa [Metric.mem_ball,dist_zero_right] using hy
  filter_upwards [hforward,hu,hsmall] with y hy hyU hySmall
  refine ⟨hy,?_⟩
  intro hyEq
  obtain ⟨t,ht2,ht3,htnorm⟩ := exists_cusp_parameter (f y) (g y) hyEq
  have htε : ‖t‖ < ε := by
    have htn : 0 ≤ ‖t‖ := norm_nonneg _
    nlinarith
  have htm : t ∈ Metric.ball (0 : ℂ) ε := by simpa [Metric.mem_ball,dist_zero_right] using htε
  obtain ⟨hjt,hUj,hfj,hgj⟩ := hball htm
  have hcoord : (f (i (j t)),g (i (j t))) = (f y,g y) := by
    apply Prod.ext
    · rw [hfj,hjt,ht2]
    · rw [hgj,hjt,ht3]
  have hpoint : i (j t) = y := (hp.localInverse_left_inv hUj).symm.trans
    ((congrArg hp.localInverse hcoord).trans (hp.localInverse_left_inv hyU))
  exact h.range_eq ▸ ⟨j t,hpoint⟩

/-- A one-branch defect-one point is a standard cusp of the reduced support. -/
theorem cusp_of_one_branch_delta_one (h : IsCurveNormalization E S i)
    (d : finrank ℂ E = 2) (ha : IsAnalyticHypersurface E S)
    (x : X) (hd : h.delta x = 1) (hc : Nat.card ↥(i ⁻¹' {x}) = 1) :
    IsOrdinaryCuspAt E S x := by
  have hx : x ∈ S := ((h.delta_pos_iff d ha x).mp (by omega)).1
  obtain ⟨b,hb⟩ := h.exists_point hx
  obtain ⟨f,g,hp,hf0,hg0,he⟩ := h.exists_square_cube_coordinates_of_one_branch d ha x hd hc b hb
  have hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x := by
    have hh := (ContinuousLinearMap.fst ℂ ℂ ℂ).contMDiff.contMDiffAt.comp x hp.contMDiffAt
    simpa [Function.comp_def] using hh
  have hcusp := h.cusp_equation_of_square_cube x b hb hc hf hf0 hp (he b hb).1 (he b hb).2
  exact ⟨fun z ↦ (f z,g z),hp,Prod.ext hf0 hg0,hcusp⟩

end IsCurveNormalization

end ComplexGeometry
