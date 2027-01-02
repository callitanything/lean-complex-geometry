module

import ComplexGeometry.Surface.Elliptic.Betti.SphereFiberFrame
import ComplexGeometry.Topology.FiberBundle.Restriction.TubeInvariantRestriction
import ComplexGeometry.Fibration.Period.Frame.RegularPeriodFrame
import ComplexGeometry.Fibration.IntegralFrame.IntegralFrameInvariants
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeInvariants
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Surface.Elliptic.Betti.RegularBetti

/-!
# The invariant cohomology on a regular open of the sphere
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open DirectImage
open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (f : IsEllipticFibration E p)
  (ha : algebraicDimension E X ≤ 1) (hχ : structureEulerChar E X = 0)

include f ha hχ

theorem exists_integralFrame_of_euler_zero (e : E ≃ₗ[ℂ] ℂ × ℂ)
    (a : RiemannSphere)
    (hreg : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    ∃ s t : integralFirstSections (⟨p,f.holomorphic.continuous⟩ : C(X,RiemannSphere))
        (regularValueOpen e f.holomorphic f.proper),
      IsIntegralFrame (⟨p,f.holomorphic.continuous⟩ : C(X,RiemannSphere)) f.proper s t := by
  have h₂ := f.firstBettiNumber_regularFiber hreg
  obtain ⟨γ,hγ⟩ := f.exists_integralFirstFrame_of_euler_zero ha hχ
  obtain ⟨_,_,_,_,s,t,_,hst,_⟩ := exists_constantPeriodFrame_regularValues e f.holomorphic
    f.proper f.surjective (fun c _ ↦ (f.connected c).isPreconnected) a hreg h₂ hγ
  exact ⟨s,t,hst⟩

theorem finrank_invariantFiberClasses_of_euler_zero
    {U : Opens RiemannSphere}
    (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) (a : U) :
    Module.finrank ℚ (invariantFiberClasses
      (⟨p,f.holomorphic.continuous⟩ : C(X,RiemannSphere)) a 1) = 2 := by
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  have hreg (x : X) (hx : p x = a.val) := hd x (hx.symm ▸ a.property)
  have h₂ := f.firstBettiNumber_regularFiber hreg
  obtain ⟨e,_⟩ := f.regular_genus
  obtain ⟨s,t,hst⟩ := f.exists_integralFrame_of_euler_zero ha hχ e a.val hreg
  have hU : U ≤ regularValueOpen e f.holomorphic f.proper := by
    intro b hb
    exact (mem_regularValueOpen e f.holomorphic f.proper b).mpr fun x hx ↦ hd x (hx.symm ▸ hb)
  let W := regularValueOpen e f.holomorphic f.proper
  let b : W := ⟨a.val,hU a.property⟩
  have hw (x : X) (hx : p x ∈ W) := (mem_regularValueOpen e f.holomorphic f.proper _).mp hx x rfl
  have ht := invariantFiberClasses_eq_top_of_integralFrame f.holomorphic f.proper
    f.surjective (U := W) hw hst b
  have hr := finrank_invariantFiberClasses_of_integralFrame f.holomorphic f.proper
    f.surjective (U := W) hw hst b (k := 2) (by simpa [b] using h₂)
  rw [ht] at hr
  rw [invariantFiberClasses_top_of_le _ hU a 1 ht]
  exact hr

end ComplexGeometry.IsEllipticFibration
