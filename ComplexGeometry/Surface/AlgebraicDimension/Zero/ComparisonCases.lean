module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.BettiCases
import ComplexGeometry.Surface.AlgebraicDimension.Zero.OnePeriod
import ComplexGeometry.Surface.AlgebraicDimension.Zero.ThreePeriods
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Comparison.Real.SquareImaginary
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.Surface.AlgebraicDimension.Zero.OrderObstruction
import ComplexGeometry.Topology.Map.LocalHomeomorphism.FiniteFibers

/-!
# Comparisons needed in algebraic dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module CategoryTheory Singular HolomorphicModule LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- Besides the case of vanishing irregularity and geometric genus,
any exception to the three surface types gives a cohomological witness.
The cover may be the identity. The only rank two test occurs on a
surface with trivial canonical bundle. -/
theorem IsMinimalSurface.algebraicDimension_zero_alternatives
    (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0) :
    (IsClassVII E X ∨ IsK3Surface E X ∨ IsComplexTorus E X) ∨
    (firstBettiNumber X = 0 ∧ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧
      finrank ℂ (canonicalLine E X).sections = 0 ∧ finrank ℂ (holomorphicCohomology E X 2) = 0 ∧
      finrank ℂ ((canonicalLine E X).cohomology 1) = 0 ∧ structureEulerChar E X = 1 ∧
      ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E X i)) ∨
    finrank ℂ (holomorphicCohomology E X 1) < finrank ℂ ((canonicalLine E X).cohomology 1) ∨
    finrank ℂ ((canonicalLine E X).cohomology 2) = 0 ∨
    (∃ (μ : Type) (B : LineCocycle E X μ), Subsingleton (B.Hom (canonicalLine E X)) ∧
      0 < finrank ℂ (B.cohomology 2)) ∨
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X) (n : ℕ),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧ (∀ x, Nat.card {y : Y // p y = x} = n) ∧
      (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = canonicalOrder E X ∨ n = canonicalOrder E X * 3) ∧
      algebraicDimension E Y = 0 ∧ firstBettiNumber X ≤ firstBettiNumber Y ∧
      ((∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E Y i)) ∨
       finrank ℂ (holomorphicCohomology E Y 2) ≠ finrank ℂ (canonicalLine E Y).sections ∨
       firstBettiNumber Y + 1 < ((2 * finrank ℂ (holomorphicCohomology E Y 1) : ℕ) : ℕ∞) ∨
       (canonicalOrder E Y = 1 ∧ firstBettiNumber Y = 3 ∧
        finrank ℂ (holomorphicCohomology E Y 1) = 2 ∧
        (¬ HasSquareImaginaryComparison E Y ∨
         ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E Y))
           (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y)),
           (∀ p : Y, ∃ (V : Opens Y) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
           (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
           2 ≤ finrank ℂ (moduleCohomology N 2)))) := by
  by_contra h
  obtain ⟨hn,h⟩ := not_or.mp h
  obtain ⟨hz,h⟩ := not_or.mp h
  obtain ⟨h₁,h⟩ := not_or.mp h
  obtain ⟨h₂,h⟩ := not_or.mp h
  obtain ⟨hl,hc⟩ := not_or.mp h
  have hA : ¬ (finrank ℂ (holomorphicCohomology E X 1) < finrank ℂ ((canonicalLine E X).cohomology 1) ∨
      finrank ℂ ((canonicalLine E X).cohomology 2) = 0 ∨
      (∃ (ι : Type) (F : LineCocycle E X ι) (s : F.sections) (D : IsCompactDivisor s),
        D.IsNumericallyConnected hm.dimension ∧ F.intersectionNumber hm.dimension F = 0 ∧
        0 < finrank ℂ (((canonicalLine E X).tensor F).cohomology 2) ∧
        Subsingleton (((canonicalLine E X).tensor F).Hom (canonicalLine E X)))) := by
    rintro (h|h|⟨ι,F,s,_,_,_,hp,hf⟩)
    · exact h₁ h
    · exact h₂ h
    · exact hl ⟨_,(canonicalLine E X).tensor F,hf,hp⟩
  have hcard (x : X) : Nat.card {y : X // id y = x} = 1 := by
    let : Unique {y : X // id y = x} :=
      ⟨⟨⟨x,rfl⟩⟩,fun y ↦ Subtype.ext y.property⟩
    exact Nat.card_unique
  have hi : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (id : X → X) :=
    (Diffeomorph.refl 𝓘(ℂ,E) X ∞).isLocalDiffeomorph
  have hX : IsCompactComplexSurface E X :=
    ⟨inferInstance,hm.hausdorff,inferInstance,inferInstance,hm.dimension⟩
  have htest := fun h ↦ hc ⟨X,_,_,inferInstance,inferInstance,id,1,hX,
    isCoveringMap_of_constant_card hi.isLocalHomeomorph Nat.one_pos hcard,
    surjective_id,hi,hcard,.inl rfl,ha,le_rfl,h⟩
  obtain ⟨hv,h⟩ := not_or.mp htest
  push Not at hv
  obtain ⟨ht,h⟩ := not_or.mp h
  obtain ⟨hb,hr⟩ := not_or.mp h
  have ht' := not_not.mp ht
  rcases betti_cases_or_triple_cover_obstruction hm.dimension ha hv ht' (le_of_not_gt hb) with
    ⟨hb',hq,hg,he⟩ | ⟨he,hcases⟩ | ⟨Y,t,c,m,k,p,hY,hcov,hs,hp,hcard',_,haY,hbY,_,_,hbad⟩
  · by_cases hg₀ : finrank ℂ (canonicalLine E X).sections = 0
    · exact hz ⟨hb',hq,hg₀,ht'.trans hg₀,by omega,by omega,hv⟩
    exact hn (.inr (.inl ((hm.k3_or_adjoint_obstruction ha hq (by omega)).resolve_right hA)))
  · rcases hcases with ⟨hbet,hq,hg⟩|⟨hbet,hq,hg⟩
    · rcases (hm.classVII_or_cover_obstruction ha hbet hq hg).resolve_left
        (fun h ↦ hn (.inl h)) with ⟨_,Y,t,c,m,k,p,hY,_,hcov,hs,hp,hdeg,haY,ho,hbY,hbad⟩|h
      · have hn' : ∃ n, (∀ x, Nat.card {y : Y // p y = x} = n) ∧
            (n = canonicalOrder E X ∨ n = canonicalOrder E X * 3) := by
          rcases hdeg with hd|hd
          · exact ⟨_,hd,.inl rfl⟩
          · exact ⟨_,hd,.inr rfl⟩
        obtain ⟨n,hd,hd'⟩ := hn'
        refine hc ⟨Y,t,c,m,k,p,n,hY,hcov,hs,hp,hd,.inr (.inr (.inr hd')),haY,hbY,?_⟩
        rcases hbad with h|h|h|⟨hb₃,hq',h⟩
        · exact .inl h
        · let : CompactSpace Y := hY.compact
          let : T2Space Y := hY.hausdorff
          have hK : (canonicalLine E Y).IsTrivial := by
            rwa [isTrivial_iff_orderOf_eq_one,orderOf_canonicalLine]
          exact .inr (.inl (hK.finrank_eq_one.symm ▸ h))
        · exact .inr (.inr (.inl h))
        · refine .inr (.inr (.inr ⟨ho,hb₃,hq',h.imp_right ?_⟩))
          rintro ⟨N,π,hs',hf,hdim⟩
          exact ⟨N,π,hs',hf,hdim.ge⟩
      · exact hA h
    · have hb' : 3 ≤ firstBettiNumber X := hbet.elim (fun h ↦ h.ge)
          (fun h ↦ le_trans (by norm_num) h.ge)
      rcases hm.torus_or_comparison_obstruction ha hb' he.ge hq (by omega) hv with
        h|h|⟨Y,t,c,m,k,p,hY,hcov,hs,hp,hdeg,_,haY,hbY,_,q,i,h⟩|⟨ho,hb₃,h⟩
      · exact hn (.inr (.inr h))
      · exact hl h
      · exact hc ⟨Y,t,c,m,k,p,2,hY,hcov,hs,hp,hdeg,.inr (.inl rfl),haY,hbY,
          .inl ⟨q,i,h⟩⟩
      · exact hr ⟨ho,hb₃,hq,h⟩
  · refine hc ⟨Y,t,c,m,k,p,3,hY,hcov,hs,hp,hcard',.inr (.inr (.inl rfl)),haY,hbY,?_⟩
    exact hbad.imp_right (Or.imp (fun h ↦ h.ne') Or.inl)

end ComplexGeometry
