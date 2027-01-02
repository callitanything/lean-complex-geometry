module
import ComplexGeometry.Curve.Residue.TwoPointResidues
import ComplexGeometry.Curve.LinearSeries.PencilIsomorphism
import ComplexGeometry.Manifold.Derivative.BijectiveLocal
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.LineBundle.Meromorphic.PencilMap
import ComplexGeometry.Curve.Sphere.Basic
import ComplexGeometry.Manifold.Derivative.LocalInverseCharts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Normalizing three points on a genus-zero curve -/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open LineCocycle RiemannSphere
open scoped RiemannSphere

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]

/-- A genus-zero compact connected curve admits a sphere coordinate with prescribed three values. -/
theorem exists_sphere_diffeomorph_three_points (hg : curveGenus B = 0)
    (a b c : B) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : B ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ RiemannSphere,
      e a = ↑(0 : ℂ) ∧ e b = infinity ∧ e c = ↑(1 : ℂ) := by
  let D := CurveDivisor.line (CurveDivisor.point a)
  obtain ⟨s,t,hs,ht⟩ := exists_pointSections_of_genus_zero hg a b
  have hsC : s.val c ≠ 0 := hs.away c hac.symm
  have htC : t.val c ≠ 0 := ht.away c hbc.symm
  let S : D.sections := (t.val c) • s
  let T : D.sections := (s.val c) • t
  have hcommon : commonZeros S T = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have hS : t.val c * s.val x = 0 := hx.1
    have hT : s.val c * t.val x = 0 := hx.2
    have hsx : s.val x = 0 := (mul_eq_zero.mp hS).resolve_left htC
    have htx : t.val x = 0 := (mul_eq_zero.mp hT).resolve_left hsC
    have hxa : x = a := by by_contra h; exact hs.away x h hsx
    have hxb : x = b := by by_contra h; exact ht.away x h htx
    exact hab (hxa.symm.trans hxb)
  let q : B → RiemannSphere := pencilMap S T hcommon
  have hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q := contMDiff_pencilMap S T hcommon
  have hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (id : B → B) := contMDiff_id
  have hd : (D.pullback hi).degree = 1 := by
    rw [D.pullback_id]
    exact (CurveDivisor.isPointSection a).degree_eq_one
  obtain ⟨hbij,hinj⟩ := pencilMap_degree_one hcommon hi hd
  have hbij' : Bijective q := by simpa [q] using hbij
  have hinj' : ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ) q x) := by simpa [q] using hinj
  have hlocal : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ q :=
    isLocalDiffeomorph_of_injective_mfderiv hq hinj'
  obtain ⟨e,he⟩ := exists_diffeomorph_of_bijective_local 𝓘(ℂ) 𝓘(ℂ) q hlocal hbij'
  refine ⟨e, ?_,?_,?_⟩
  · rw [he]
    apply (pencilMap_eq_coe_iff S T hcommon 0).mpr
    change t.val c * s.val a = 0 * (s.val c * t.val a)
    simp [hs.at_point]
  · rw [he]
    apply (pencilMap_eq_infinity_iff S T hcommon).mpr
    change s.val c * t.val b = 0
    simp [ht.at_point]
  · rw [he]
    apply (pencilMap_eq_coe_iff S T hcommon 1).mpr
    change t.val c * s.val c = 1 * (s.val c * t.val c)
    simp [mul_comm]
end ComplexGeometry
