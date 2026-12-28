module

public import ComplexGeometry.LineBundle.Sheaf.HomSheaf

/-!
# Recover a map of line bundles from a map of their module sheaves

At a point, evaluate on the frame preferred at that point, using its entire
open as the domain. Naturality permits restriction to a smaller open.
Linearity over the local function ring then determines the image of any
section at the point.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory Opposite

variable {E ι κ ν : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ} {N : LineCocycle E M ν}

/-- The scalar of a sheaf map in the preferred frames at each point. -/
def moduleScalar (f : L.moduleSheaf ⟶ K.moduleSheaf) (x : M) : ℂ :=
  (moduleApp f (L.domain (L.indexAt x))
    (L.localFrame (le_refl (L.domain (L.indexAt x))))).val ⟨x, L.mem_domain x⟩

theorem moduleApp_apply (f : L.moduleSheaf ⟶ K.moduleSheaf) {U : Opens M} (s : L.sectionsOn U) (x : U) :
    (moduleApp f U s).val x = moduleScalar f x.val * s.val x := by
  let i := L.indexAt x.val
  let W : Opens M := U ⊓ L.domain i
  let z : W := ⟨x.val, x.property, L.mem_domain x.val⟩
  let t := L.restrictSections (inf_le_left : W ≤ U) s
  let frame := L.localFrame (inf_le_right : W ≤ L.domain i)
  let g := L.localCoeffEquiv (inf_le_right : W ≤ L.domain i) t
  have hr : g • frame = t := (L.localCoeffEquiv (inf_le_right : W ≤ L.domain i)).symm_apply_apply t
  have he := congrFun (congrArg Subtype.val (map_smul (moduleApp f W) g frame)) z
  rw [hr] at he
  have hu := congrFun (congrArg Subtype.val (restrict_moduleApp f (inf_le_left : W ≤ U) s)) z
  have hf := congrFun (congrArg Subtype.val
    (restrict_moduleApp f (inf_le_right : W ≤ L.domain i) (L.localFrame le_rfl))) z
  have hg : g z = s.val x := by
    rw [show g = L.localCoeffEquiv (inf_le_right : W ≤ L.domain i) t from rfl,
      L.localCoeffEquiv_apply]
    change L.factor (L.indexAt x.val) (L.indexAt x.val) x.val * s.val x = _
    rw [L.self _ _ (L.mem_domain x.val), one_mul]
  change (moduleApp f U s).val x = _ at hu
  change moduleScalar f x.val = (moduleApp f W frame).val z at hf
  change (moduleApp f W t).val z = g z * (moduleApp f W frame).val z at he
  rw [← hu, ← hf, hg] at he
  exact he.trans (mul_comm _ _)

theorem moduleScalar_mem (f : L.moduleSheaf ⟶ K.moduleSheaf) :
    moduleScalar f ∈ (L.homLine K).sections := by
  apply (L.mem_hom_iff_sectionsOn K).mpr
  intro U s
  have he : (fun y : U ↦ moduleScalar f y.val * s.val y) = (moduleApp f U s).val := by
    funext y
    exact (moduleApp_apply f s y).symm
  rw [he]
  exact (moduleApp f U s).property

@[simp]
theorem moduleScalar_moduleMap (a : L.Hom K) :
    moduleScalar a.moduleMap = a.val := by
  funext x
  unfold moduleScalar
  rw [moduleApp_moduleMap, Hom.mapOn_apply, localFrame_apply, L.self _ _ (L.mem_domain x), mul_one]

/-- Holomorphic multipliers are exactly the maps of the module sheaves. -/
def homEquivModuleMap (L : LineCocycle E M ι) (K : LineCocycle E M κ) :
    L.Hom K ≃ (L.moduleSheaf ⟶ K.moduleSheaf) where
  toFun a := a.moduleMap
  invFun f := ⟨moduleScalar f, moduleScalar_mem f⟩
  left_inv := by
    intro a
    apply Subtype.ext
    exact moduleScalar_moduleMap a
  right_inv := by
    intro f
    apply moduleMap_ext
    intro U s
    apply Subtype.ext
    funext x
    rw [moduleApp_moduleMap, Hom.mapOn_apply, moduleApp_apply]

theorem Hom.moduleMap_injective :
    Injective (Hom.moduleMap : L.Hom K → (L.moduleSheaf ⟶ K.moduleSheaf)) := by
  exact (homEquivModuleMap L K).injective

end ComplexGeometry.LineCocycle
