module

import ComplexGeometry.Surface.Intersection.PencilFiber
import ComplexGeometry.Fibration.Stein.Factorization
import ComplexGeometry.LineBundle.Meromorphic.PencilMember
public import ComplexGeometry.LineBundle.Meromorphic.PencilMap
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Curve.Sphere.Basic

/-!
# The connected factor of a base point free pencil of canonical degree zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle RiemannSphere

open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable (d : finrank ℂ E = 2) (hK : (canonicalLine E M).IsNefOnCurves d)
  {ι : Type*} {L : LineCocycle E M ι} (hL : (canonicalLine E M).intersectionNumber d L = 0)

include hK hL

/-- The pencil is recovered after a finite surjection from the new base.
The original members need not be connected. -/
theorem exists_elliptic_factor_of_canonical_degree_zero (s t : L.sections)
    (h : commonZeros s t = ∅) (ht : t ≠ 0) (hn : ∀ c : ℂ, s ≠ c • t) :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B) (r : B → RiemannSphere), IsEllipticFibration E p ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ r ∧ r ∘ p = pencilMap s t h ∧ Surjective r ∧
      IsProperMap r ∧ ∀ z, (r ⁻¹' {z}).Finite := by
  have hf := contMDiff_pencilMap s t h
  obtain ⟨B, top, chart, man, hT, hC, hN, p, r, hp, hr, he, hs, hsr, _, hpr, hc, hfin, _⟩ :=
    exists_stein_factorization_curve hf hf.continuous.isProperMap (surjective_pencilMap s t h ht hn)
  let hB : CompactSpace B := hs.compactSpace hp.continuous
  refine ⟨B, top, chart, man, hT, hB, hC, hN, p, r, ?_, hr, he, hsr, hpr, hfin⟩
  apply isEllipticFibration_of_fiber_members d hK hL hp hc
  intro b
  obtain ⟨u, _, hu, hz⟩ := exists_pencil_member s t h ht hn (r b)
  refine ⟨u, hu, fun x hx ↦ (hz x ?_).1⟩
  rw [← he, Function.comp_apply, hx]

end ComplexGeometry
