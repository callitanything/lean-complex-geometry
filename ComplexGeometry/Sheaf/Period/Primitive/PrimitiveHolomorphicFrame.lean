module

public import ComplexGeometry.Sheaf.Coefficient.Map.LocalIntegralMap
import ComplexGeometry.Sheaf.Module.Frame.FrameMultiple
import ComplexGeometry.Fibration.IntegralFrame.RegularPrimitiveSection
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Topology.Betti.Basic

/-!
# Passing from a holomorphic frame to the image of a primitive integral section
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  (e : E ≃ₗ[ℂ] F × ℂ) {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p)
  (hs : Surjective p) [SecondCountableTopology X]
  {U : Opens B} [SecondCountableTopology ↥U] [PreconnectedSpace ↥U]
  (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))

include e hs hd

theorem exists_primitive_of_frame_regular (a : U)
    (ha : bettiNumber ↥(p ⁻¹' {a.val}) 1 = 2)
    {z : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U}
    (hz : HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp) (localIntegralToHolomorphic hp U z)) :
    ∃ (n : ℕ) (_ : 0 < n) (s : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U),
      n • s = z ∧ IsPrimitiveIntegralSection (⟨p, hp.continuous⟩ : C(X, B)) hpr s ∧
      HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp) (localIntegralToHolomorphic hp U s) := by
  have hz0 : z ≠ 0 := by
    intro hzero
    apply hz.ne_zero a
    rw [hzero, map_zero]
  obtain ⟨n, hn, s, he, hprim⟩ :=
    exists_primitive_integral_section_of_regular e hp hpr hs hd a ha hz0
  refine ⟨n, hn, s, he, hprim, ?_⟩
  apply (HolomorphicModule.isFrame_nsmul_iff hn).1
  have he' := congrArg (localIntegralToHolomorphic hp U) he
  rw [map_nsmul] at he'
  rw [he']
  exact hz

end ComplexGeometry
