module

import ComplexGeometry.Sheaf.Period.EllipticCurve.TranslationRealization
import ComplexGeometry.Sheaf.Period.EllipticCurve.PeriodPairClass
public import ComplexGeometry.Algebra.Lattice.Complex.NormalizedPeriodPair
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# Realizing two integral classes with a common period ratio on an elliptic curve
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open ANNS.ChapterII
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X]

theorem exists_ellipticPeriodClasses {τ : ℂ} (hτ : 0 < τ.im) :
    let T := AddAction.orbitRel.Quotient (normalizedPeriodPair hτ).lattice ℂ
    ∃ a b : Hs (GX (TopCat.of T) ℤ) 1, ∀ x y : Hs (GX (TopCat.of X) ℤ) 1,
      τ • integralHolomorphicClass E X 1 x = integralHolomorphicClass E X 1 y →
        ∃ (f : X → T) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f),
          BaseMap.pullConstant (TopCat.ofHom ⟨f, hf.continuous⟩) ℤ 1 a = x ∧
          BaseMap.pullConstant (TopCat.ofHom ⟨f, hf.continuous⟩) ℤ 1 b = y := by
  let L := (normalizedPeriodPair hτ).lattice
  let T := AddAction.orbitRel.Quotient L ℂ
  obtain ⟨c, hc⟩ := exists_holomorphic_pullback_of_class_eq_zero
    (E := E) (X := X) (L := L) (periodEmbedding τ) (injective_periodEmbedding hτ)
    (fun z ↦ mem_normalizedPeriodPair_lattice hτ)
  let a := Sheaf.H.map (coefficient (TopCat.of T) (LinearMap.fst ℤ ℤ ℤ)) 1 c
  let b := Sheaf.H.map (coefficient (TopCat.of T) (LinearMap.snd ℤ ℤ ℤ)) 1 c
  refine ⟨a, b, ?_⟩
  intro x y hxy
  have hzero : constantHolomorphicClass E X (periodEmbedding τ) 1 (constantPairClass x y) = 0 := by
    rw [constantHolomorphicClass_periodEmbedding, ← hxy, sub_self]
  obtain ⟨f, hf, hfc⟩ := hc (constantPairClass x y) hzero
  refine ⟨f, hf, ?_, ?_⟩
  · change BaseMap.pullConstant (TopCat.ofHom ⟨f, hf.continuous⟩) ℤ 1
      (Sheaf.H.map (coefficient (TopCat.of T) (LinearMap.fst ℤ ℤ ℤ)) 1 c) = x
    rw [BaseMap.pullConstant_coeff, hfc, constantPairClass_fst]
  · change BaseMap.pullConstant (TopCat.ofHom ⟨f, hf.continuous⟩) ℤ 1
      (Sheaf.H.map (coefficient (TopCat.of T) (LinearMap.snd ℤ ℤ ℤ)) 1 c) = y
    rw [BaseMap.pullConstant_coeff, hfc, constantPairClass_snd]

end ComplexGeometry
