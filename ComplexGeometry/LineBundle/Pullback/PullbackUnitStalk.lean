module

public import ComplexGeometry.Sheaf.Finite.DirectImage.FiniteStalk
public import ComplexGeometry.LineBundle.Pullback.PullbackUnit
public import ComplexGeometry.LineBundle.Stalk.LineStalk
public import ComplexGeometry.LineBundle.Section.OnSubset.RestrictionGerm

/-!
# Pullback of the coefficient of a line on each branch
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {b : B} {x : M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)

open holomorphicGerms

namespace LineCocycle

variable {κ : Type*} {K : LineCocycle E M κ}

theorem RepresentsCoeff.directStalkComponent {v : moduleStalk K.moduleSheaf (i b)} {f : M → ℂ}
    (h : RepresentsCoeff v f) :
    RepresentsCoeff (L := K.pullback hi)
      (ComplexGeometry.directStalkComponent hi (K.pullback hi).moduleSheaf (rfl : i b = i b)
        (moduleStalkMap (i b) (K.pullbackUnit hi) v)) (f ∘ i) := by
  obtain ⟨U,hb,s,rfl,hs⟩ := h
  refine ⟨fiberTube hi.continuous U,show b ∈ fiberTube hi.continuous U from hb,
    K.pullbackOn hi U s,?_,fun a ↦ ?_⟩
  · refine Eq.trans ?_ (congrArg (ComplexGeometry.directStalkComponent hi (K.pullback hi).moduleSheaf
      (rfl : i b = i b)) (moduleStalkMap_germ (K.pullbackUnit hi) hb s).symm)
    exact (congrArg (moduleGerm (K.pullback hi).moduleSheaf
      (show b ∈ fiberTube hi.continuous U from hb)) (K.pullbackUnit_app hi s)).symm.trans
      (directStalkComponent_germ hi (K.pullback hi).moduleSheaf (rfl : i b = i b) hb
        ((K.pullbackUnit hi).val.app (op U) s)).symm
  · exact hs ⟨i a.val,a.property⟩

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ B]

theorem stalkEquiv_pullbackUnit (v : moduleStalk K.moduleSheaf (i b)) :
    (K.pullback hi).stalkEquiv b (directStalkComponent hi (K.pullback hi).moduleSheaf
      (rfl : i b = i b) (moduleStalkMap (i b) (K.pullbackUnit hi) v)) =
      holomorphicGerms.pullback (hi b) (K.stalkEquiv (i b) v) := by
  obtain ⟨f,hf,h⟩ := exists_representsCoeff v
  exact ((h.directStalkComponent hi).stalkCoeff_eq (hf.comp b (hi b))).trans
    ((pullback_ofFun (hi b) hf).symm.trans
      (congrArg (holomorphicGerms.pullback (hi b)) (h.stalkCoeff_eq hf).symm))

end LineCocycle

end ComplexGeometry
