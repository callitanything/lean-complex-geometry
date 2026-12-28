module

public import ComplexGeometry.Fibration.Tube.Comparison.TubeCoefficientSections
public import ComplexGeometry.Fibration.Tube.Integral.IntegralTubeRestrict
public import ComplexGeometry.Sheaf.Coefficient.Map.LocalCoefficientSection

/-!
# Detecting a relation on holomorphic cohomology after shrinking a tube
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

variable {E F : Type*} {X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace F B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ p)
  {P Q : Type} [AddCommGroup P] [AddCommGroup Q] (a : P →+ ℂ) (d : Q →+ ℂ)
  {U : Opens B} {b : B}

attribute [local instance] push_leftExact push_additive enough has_ext

set_option backward.isDefEq.respectTransparency false in
theorem exists_tube_holomorphicSections [T2Space X]
    [ParacompactSpace ↥(Opens.comap (⟨p, hp.continuous⟩ : C(X, B)) U)]
    (hb : b ∈ U) (x : Hs (GX (TopCat.of (Opens.comap (⟨p, hp.continuous⟩ : C(X, B)) U)) P) 1)
    (y : Hs (GX (TopCat.of (Opens.comap (⟨p, hp.continuous⟩ : C(X, B)) U)) Q) 1)
    (he : localCoefficientSection hp a U (constantTubeEdge _ (injectiveResolution (GX (TopCat.of X) P)) U x) =
      localCoefficientSection hp d U (constantTubeEdge _ (injectiveResolution (GX (TopCat.of X) Q)) U y)) :
    ∃ V : Opens B, V ≤ U ∧ b ∈ V ∧
      ∀ {W : Opens B} (i : W ≤ U), W ≤ V →
        Sheaf.H.map (constantToHolomorphic E ↥(Opens.comap (⟨p, hp.continuous⟩ : C(X, B)) W) a) 1
            (BaseMap.pullConstant (TopCat.ofHom (smallerTubeInclusion (⟨p, hp.continuous⟩ : C(X, B)) i)) P 1 x) =
          Sheaf.H.map (constantToHolomorphic E ↥(Opens.comap (⟨p, hp.continuous⟩ : C(X, B)) W) d) 1
            (BaseMap.pullConstant (TopCat.ofHom (smallerTubeInclusion (⟨p, hp.continuous⟩ : C(X, B)) i)) Q 1 y) := by
  let J := injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E X))
  let K := injectiveResolution (holomorphicAdditiveSheaf E X)
  let I := injectiveResolution (GX (TopCat.of X) P)
  let L := injectiveResolution (GX (TopCat.of X) Q)
  obtain ⟨V, hVU, hbV, hV⟩ := DirectImage.exists_tube_coefficientSections
    (holomorphicFunctionsMap hp).ringMap J K (constantToHolomorphic E X a)
    (constantToHolomorphic E X d) I L hb x y he
  refine ⟨V, hVU, hbV, ?_⟩
  intro W i hWV
  let j := TopCat.ofHom (smallerTubeInclusion (⟨p, hp.continuous⟩ : C(X, B)) i)
  have hj : ∀ z, p (j z).val ∈ V := fun z ↦ hWV z.property
  let hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞
      (Subtype.val : ↥(Opens.comap (⟨p, hp.continuous⟩ : C(X, B)) W) → X) := contMDiff_subtypeVal
  have hh := hV j hj (holomorphicAdditiveMap hf)
    (constantToHolomorphic E _ a) (constantToHolomorphic E _ d)
    (constantToHolomorphic_natural hf a) (constantToHolomorphic_natural hf d)
  exact hh

end ComplexGeometry
