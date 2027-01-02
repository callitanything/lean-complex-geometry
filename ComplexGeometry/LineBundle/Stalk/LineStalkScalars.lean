module

import ComplexGeometry.Sheaf.Stalk.StalkScalarAction
public import ComplexGeometry.Divisor.Structure.DivisorStalk
public import ComplexGeometry.Sheaf.InverseImage.Germ.GermProduct

/-!
# Scalar action in a frame and in a restricted line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U V : Opens M} {x : M}
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

open scoped moduleStalk

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ} {s : L.sections}

theorem stalkEquiv_smul (u : holomorphicGerms E x) (v : moduleStalk L.moduleSheaf x) :
    L.stalkEquiv x (u • v) = u * L.stalkEquiv x v := by
  obtain ⟨g,hg,hr⟩ := exists_representsCoeff v
  change stalkCoeff _ = _ * stalkCoeff v
  rw [hr.stalkCoeff_eq hg]
  obtain ⟨U,hx,a,rfl,ha⟩ := hr
  obtain ⟨V,i,hy,f,rfl⟩ := exists_ofOpen u hx
  have hv : RepresentsCoeff (ofOpen E hy f • moduleGerm L.moduleSheaf hx a)
      (holomorphicGerms.extend f * g) := by
    refine ⟨V,hy,f • L.restrictSections i a,?_,?_⟩
    · rw [← moduleGerm_res (A := L.moduleSheaf) i hy a, ofOpen_smul_moduleGerm]
      rfl
    · intro y
      rw [Pi.mul_apply,extend_apply f y.property,ha ⟨y.val,i y.property⟩]
      exact mul_left_comm _ _ _
  exact hv.stalkCoeff_eq ((contMDiffAt_extend f hy).mul hg)

variable (s) (K) (x)

theorem divisorGerm_mul (u v : holomorphicGerms E x) :
    divisorGerm s K x (u * v) = u • divisorGerm s K x v := by
  have he : (K.stalkEquiv x).symm (u*v) = u • (K.stalkEquiv x).symm v := by
    apply (K.stalkEquiv x).injective
    rw [stalkEquiv_smul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  change moduleStalkMap _ _ ((K.stalkEquiv x).symm (u*v)) = _
  rw [he,moduleStalkMap_smul]
  rfl

theorem divisorGerm_eq_smul (u : holomorphicGerms E x) :
    divisorGerm s K x u = u • divisorGerm s K x 1 :=
  (congrArg (divisorGerm s K x) (mul_one u).symm).trans (divisorGerm_mul (s := s) (K := K) (x := x) u 1)

end LineCocycle

end ComplexGeometry
