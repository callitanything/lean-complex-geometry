module

public import ComplexGeometry.Sheaf.Function.HolomorphicFunctions
public import ComplexGeometry.Sheaf.Cohomology.CohomologyZero
public import Oka.ModuleStalk

/-!
# Complex stalks of holomorphic modules
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Module
open Oka Oka.Transfer Oka.Grauert Oka.Grauert.AtPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  {U V : Opens M} {x : M}

variable (E M) in
def stalkConstants : ℂ →+* K (holomorphicFunctions E M) where
  toFun c := ⟨(show HolomorphicFunction E (⊤ : Opens M) from ⟨fun _ ↦ c, contMDiff_const⟩),
    c, fun _ ↦ rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable (A) in
/-- The stalk as a complex vector space. -/
def moduleStalk (x : M) : Type :=
  G (B := holomorphicFunctions E M) A x

instance moduleStalkGroup : AddCommGroup (moduleStalk A x) :=
  inferInstanceAs (AddCommGroup (G (B := holomorphicFunctions E M) A x))

instance moduleStalkModule : Module ℂ (moduleStalk A x) :=
  Module.compHom (G (B := holomorphicFunctions E M) A x) (stalkConstants E M)

variable (A) in
/-- Taking the germ at a point of an open set. -/
def moduleGerm (hx : x ∈ U) : A.val.obj (op U) →+ moduleStalk A x :=
  ((presheaf (B := holomorphicFunctions E M) A).germ U x hx).hom.toAddMonoidHom

theorem moduleGerm_scalarEnd (hx : x ∈ U) (c : ℂ) (s : A.val.obj (op U)) :
    moduleGerm A hx ((scalarEnd A c).val.app (op U) s) = c • moduleGerm A hx s :=
  at_scale (B := holomorphicFunctions E M) (M := A) hx (stalkConstants E M c) s

theorem moduleGerm_res (i : V ≤ U) (hx : x ∈ V) (s : A.val.obj (op U)) :
    moduleGerm A hx (rst A i s) = moduleGerm A (i hx) s :=
  at_res (B := holomorphicFunctions E M) (M := A) i hx s

theorem exists_moduleGerm (t : moduleStalk A x) (hx : x ∈ U) :
    ∃ (V : Opens M) (_ : V ≤ U) (h : x ∈ V) (s : A.val.obj (op V)), moduleGerm A h s = t :=
  repr (B := holomorphicFunctions E M) (M := A) t hx

theorem moduleGerm_eq {hx : x ∈ U} {hy : x ∈ V} {s : A.val.obj (op U)} {t : A.val.obj (op V)}
    (he : moduleGerm A hx s = moduleGerm A hy t) :
    ∃ (W : Opens M) (_ : x ∈ W) (i : W ≤ U) (j : W ≤ V), rst A i s = rst A j t :=
  common (B := holomorphicFunctions E M) (M := A) (h := hx) (k := hy) (x := s) (y := t) he

theorem moduleGerm_eq_zero {hx : x ∈ U} {s : A.val.obj (op U)} (he : moduleGerm A hx s = 0) :
    ∃ (W : Opens M) (_ : x ∈ W) (i : W ≤ U), rst A i s = 0 :=
  vanishes (B := holomorphicFunctions E M) (M := A) (h := hx) (x := s) he

def moduleStalkMap (x : M) (f : A ⟶ B) : moduleStalk A x →ₗ[ℂ] moduleStalk B x where
  toFun := morph (B := holomorphicFunctions E M) x f
  map_add' := map_add _
  map_smul' c v := map_smul (morph (B := holomorphicFunctions E M) x f) (stalkConstants E M c)
    (show G (B := holomorphicFunctions E M) A x from v)

theorem moduleStalkMap_germ (f : A ⟶ B) (hx : x ∈ U) (s : A.val.obj (op U)) :
    moduleStalkMap x f (moduleGerm A hx s) = moduleGerm B hx (f.val.app (op U) s) :=
  morph_germ (B := holomorphicFunctions E M) f hx s

theorem surjective_moduleStalkMap (x : M) (f : A ⟶ B) [Epi f] :
    Surjective (moduleStalkMap x f) :=
  @onto M _ (holomorphicFunctions E M) A B x f (inferInstanceAs (Epi f))

end ComplexGeometry
