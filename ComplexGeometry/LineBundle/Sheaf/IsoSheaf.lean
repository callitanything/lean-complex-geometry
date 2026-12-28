module

public import ComplexGeometry.LineBundle.Sheaf.FullFaithful
public import ComplexGeometry.LineBundle.Morphism.Iso

/-!
# Isomorphisms of lines and of their modules of sections
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory Opposite

variable {E ι κ ν : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ} {N : LineCocycle E M ν}

/-- A line bundle isomorphism gives a module isomorphism. -/
def Iso.moduleIso (e : L.Iso K) : L.moduleSheaf ≅ K.moduleSheaf where
  hom := e.hom.moduleMap
  inv := e.symm.hom.moduleMap
  hom_inv_id := by
      rw [← Hom.moduleMap_comp, e.symm_comp, Hom.moduleMap_identity]
  inv_hom_id := by
      rw [← Hom.moduleMap_comp, e.comp_symm, Hom.moduleMap_identity]

theorem moduleScalar_ne_zero (f : L.moduleSheaf ≅ K.moduleSheaf) (x : M) :
    moduleScalar f.hom x ≠ 0 := by
  let a : L.Hom K := (homEquivModuleMap L K).symm f.hom
  let b : K.Hom L := (homEquivModuleMap K L).symm f.inv
  have he : b.comp a = Hom.identity L := by
    apply Hom.moduleMap_injective
    rw [Hom.moduleMap_comp]
    have ha : a.moduleMap = f.hom := (homEquivModuleMap L K).apply_symm_apply f.hom
    have hb : b.moduleMap = f.inv := (homEquivModuleMap K L).apply_symm_apply f.inv
    rw [ha, hb, Hom.moduleMap_identity]
    exact f.hom_inv_id
  have hx := congrFun (congrArg Subtype.val he) x
  change b.val x * moduleScalar f.hom x = 1 at hx
  intro hz
  rw [hz, mul_zero] at hx
  exact zero_ne_one hx

/-- Recover the isomorphism by taking local multipliers of the forward map. -/
def isoOfModuleIso (f : L.moduleSheaf ≅ K.moduleSheaf) : L.Iso K where
  hom := (homEquivModuleMap L K).symm f.hom
  ne_zero := moduleScalar_ne_zero f

/-- The two constructions are inverse also on individual isomorphisms. -/
def isoEquivModuleIso (L : LineCocycle E M ι) (K : LineCocycle E M κ) :
    L.Iso K ≃ (L.moduleSheaf ≅ K.moduleSheaf) where
  toFun e := e.moduleIso
  invFun f := isoOfModuleIso f
  left_inv := by
    intro e
    apply Iso.ext
    apply Subtype.ext
    exact moduleScalar_moduleMap e.hom
  right_inv := by
    intro f
    apply CategoryTheory.Iso.ext
    exact (homEquivModuleMap L K).apply_symm_apply f.hom

end ComplexGeometry.LineCocycle
