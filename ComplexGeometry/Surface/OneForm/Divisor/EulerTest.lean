module

import ComplexGeometry.Surface.OneForm.Divisor.Saturation
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.OneForm.Wedge
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# The intersection term for the saturated kernel of a holomorphic one-form
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.holomorphicOneForms

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {α β : holomorphicOneForms E X}

omit [ConnectedSpace X] in
theorem contracted_intersection (d : finrank ℂ E = 2) {ι : Type*} (D : LineCocycle E X ι) :
    let L := ((canonicalLine E X).power (-1 : ℤ)).tensor D
    L.intersectionNumber d (L.homLine ((canonicalLine E X).power (-1 : ℤ))) =
          (canonicalLine E X).intersectionNumber d D - D.intersectionNumber d D := by
  dsimp only
  rw [intersectionNumber_homLine_right, intersectionNumber_tensor_right]
  simp only [intersectionNumber_tensor_left, intersectionNumber_power_left]
  ring

/-- The divisor is supported on the zeros of the first form. It divides
the given exterior product with multiplicities. The residual map and
its intersection term can be used in the twisted Euler inequality. -/
theorem exists_divisor_tangent_map (d : finrank ℂ E = 2) (b : Basis (Fin 2) ℂ E)
    (h : wedge b α β ≠ 0) :
    ∃ (ι : Type) (D : LineCocycle E X ι) (s : D.sections), s ≠ 0 ∧
      (∀ x, s.val x = 0 → α.val x = 0) ∧
      DividesSection (K := (canonicalLine E X).power 1) s (wedge b α β) ∧
      let L := ((canonicalLine E X).power (-1 : ℤ)).tensor D
      ∃ V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y, (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
        {x | V x = 0}.Finite ∧
        L.intersectionNumber d (L.homLine ((canonicalLine E X).power (-1 : ℤ))) =
          (canonicalLine E X).intersectionNumber d D - D.intersectionNumber d D ∧
        ∀ x, α.val x = 0 ↔ s.val x = 0 ∨ V x = 0 := by
  let e : E ≃ₗ[ℂ] ℂ × ℂ := LinearEquiv.ofFinrankEq _ _ (by simp [finrank_prod,d])
  have T : IsCompactDivisor (L := (canonicalLine E X).power 1) (wedge b α β) :=
    IsCompactDivisor.of_dense (LineCocycle.dense_nonzero (L := (canonicalLine E X).power 1)
      (s := wedge b α β) h)
  obtain ⟨ι,D,s,hd,hs,V,hV,hf,hv⟩ := exists_saturated_map e d T
  have hn : s ≠ 0 := by
    obtain ⟨x,hx⟩ := hd.nonempty
    exact fun he ↦ hx (congrFun (congrArg Subtype.val he) x)
  refine ⟨ι,D,s,hn,hs.zero,hs.divides_wedge hd b β,V,hV,hf,contracted_intersection d D,?_⟩
  intro x
  have hh : (α.val x).toLinearMap = 0 ↔ s.val x = 0 ∨ (V x : E) = 0 := by
    rw [← (surfaceVector e).map_eq_zero_iff, ← hv x]
    exact smul_eq_zero
  refine Iff.trans ?_ hh
  exact ⟨fun hx ↦ by rw [hx]; rfl,fun hx ↦ by ext v; exact LinearMap.congr_fun hx v⟩

end ComplexGeometry.holomorphicOneForms
