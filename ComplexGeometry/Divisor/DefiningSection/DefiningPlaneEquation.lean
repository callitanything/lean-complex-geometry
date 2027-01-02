module

public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.Divisor.Equation.PlaneEquation
public import ComplexGeometry.Surface.Blowup.Basic
public import ComplexGeometry.Surface.Blowup.PointIncidence
import ComplexGeometry.Manifold.Embedding.SliceCoordinates
import ComplexGeometry.Surface.Resolution.Equation.PlaneInverse

/-!
# Equations of transverse sections in plane charts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} {s : L.sections}
  {x : X} {φ : ℂ × ℂ → X} {p : ℂ × ℂ} {F : ℂ × ℂ → ℂ}

variable [IsManifold 𝓘(ℂ,E) ∞ X] {S : Set X}

/-- In any chart where the support is the vertical axis, the section
cutting it out transversely is associated to the first coordinate. -/
theorem IsDefiningSection.isPlaneEquation_fst (h : IsDefiningSection s S)
    (hφ : IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ φ p)
    (hs : ∀ᶠ q in 𝓝 p, φ q ∈ S ↔ q.1 = 0) :
    IsPlaneEquation s φ Prod.fst p := by
  have h₁ : IsRegularEquationAt (ℂ × ℂ) {z : ℂ × ℂ | z.1 = 0}
      (L.coeff s.val (L.indexAt (φ p)) ∘ φ) p :=
    (h.equation (L.mem_domain _)).comap hφ (hs.mono fun _ h' ↦ h'.symm)
  exact ⟨hφ,h₁.associated (isRegularEquationAt_fst p)⟩

end LineCocycle

open RiemannSphere
open scoped RiemannSphere

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X]

variable {φ : ℂ × ℂ → X} {ψ : ℂ × ℂ → PointBlowup e a} {c : Bool} {z : ℂ}

omit [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem exceptional_iff_of_adapted_chart
    (h : IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ φ 0) (h0 : φ 0 = a)
    (he : blowdown e a ∘ ψ =ᶠ[𝓝 (0,z)] φ ∘ model c) :
    ∀ᶠ q in 𝓝 ((0,z) : ℂ × ℂ), ψ q ∈ range (exceptional e a) ↔ q.1 = 0 := by
  have ht := (analyticAt_model c (0,z)).continuousAt.tendsto
  rw [(model_eq_zero _ _).mpr rfl] at ht
  filter_upwards [he,ht.eventually h.localInverse_eventuallyEq_left] with q hq hi
  rw [range_exceptional]
  change (blowdown e a ∘ ψ) q = a ↔ _
  rw [hq,comp_apply,← model_eq_zero c q]
  constructor
  · intro ha
    exact hi.symm.trans ((congrArg h.localInverse (ha.trans h0.symm)).trans
      (h.localInverse_left_inv h.localInverse_mem_target))
  · intro ha
    rw [ha,h0]

end PointBlowup

end ComplexGeometry
