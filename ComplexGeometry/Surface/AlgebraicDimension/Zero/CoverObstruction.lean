module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.CanonicalCover
import ComplexGeometry.Surface.AlgebraicDimension.Zero.TrivialTriple
import ComplexGeometry.Surface.AlgebraicDimension.Zero.TrivialExtension
import ComplexGeometry.Topology.Map.LocalHomeomorphism.CompositeDegree
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Comparison.Real.SquareImaginary
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Topology.Map.LocalHomeomorphism.FiniteFibers

/-!
# A cohomological obstruction on a cover of bounded degree
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module CategoryTheory Singular HolomorphicModule LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- A non-torus with torsion canonical bundle and a nonzero period
has a witness on the canonical cover or on a triple cover of it.
The composite is finite and unramified. No cyclicity of the composite
is asserted. -/
theorem exists_cover_of_torsion_not_torus
    (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hb : 0 < firstBettiNumber X) (ht : 0 < canonicalOrder E X)
    (hn : ¬ IsComplexTorus E X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsMinimalSurface E Y ∧
      IsCoveringMap p ∧ Surjective p ∧ IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧
      ((∀ x, Nat.card {y : Y // p y = x} = canonicalOrder E X) ∨
       (∀ x, Nat.card {y : Y // p y = x} = canonicalOrder E X * 3)) ∧
      algebraicDimension E Y = 0 ∧ canonicalOrder E Y = 1 ∧
      firstBettiNumber X ≤ firstBettiNumber Y ∧
      ((∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E Y i)) ∨
       finrank ℂ (holomorphicCohomology E Y 2) ≠ 1 ∨
       firstBettiNumber Y + 1 < ((2 * finrank ℂ (holomorphicCohomology E Y 1) : ℕ) : ℕ∞) ∨
       (firstBettiNumber Y = 3 ∧ finrank ℂ (holomorphicCohomology E Y 1) = 2 ∧
         (¬ HasSquareImaginaryComparison E Y ∨
          ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E Y))
           (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y)),
           (∀ p : Y, ∃ (V : Opens Y) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
           (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
           finrank ℂ (moduleCohomology N 2) = 2))) := by
  obtain ⟨Y,t,c,m,k,p,hY,hm,hc,hs,hp,hcard,_,ho,haY,hbY,_,he⟩ :=
    exists_canonical_cover_of_algebraicDimension_zero d ha ht
  let : T2Space Y := hY.hausdorff
  let : CompactSpace Y := hY.compact
  by_cases hz : structureEulerChar E Y = 0
  · exact ⟨Y,t,c,m,k,p,hY,hm,hc,hs,hp,.inl hcard,haY,ho,hbY,
      rank_two_obstruction_of_trivial_canonical d haY ho hz (hn ∘ he.mp)⟩
  obtain ⟨Z,t',c',m',k',q,hZ,hmZ,_,hqs,hq,h3,_,haZ,hoZ,hbZ,hbad⟩ :=
    exists_triple_cover_of_trivial_canonical d haY ho (hb.trans_le hbY) hz
  let : T2Space Z := hZ.hausdorff
  have hc' (x : X) : Nat.card {z : Z // (p ∘ q) z = x} = canonicalOrder E X * 3 :=
    card_fiber_comp_of_positive ht (by decide : 0 < 3) (hcard x) (fun y _ ↦ h3 y)
  have hloc : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (p ∘ q) :=
    fun z ↦ (hq z).comp _ _ (hp (q z))
  have hcov := isCoveringMap_of_constant_card hloc.isLocalHomeomorph
    (Nat.mul_pos ht (by decide : 0 < 3)) hc'
  exact ⟨Z,t',c',m',k',p ∘ q,hZ,hmZ,hcov,hs.comp hqs,hloc,.inr hc',haZ,hoZ,
    hbY.trans hbZ,hbad.imp_right (Or.imp_right Or.inl)⟩

end ComplexGeometry
