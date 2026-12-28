module

public import ComplexGeometry.Sheaf.Module.Local.ModuleStalk
public import Oka.StalkQuotient
public import Oka.DisjointSections

/-!
# Exactness tests on complex stalks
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
  {C : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

theorem eq_of_moduleGerm_eq {s t : A.val.obj (op U)}
    (h : ∀ y (hy : y ∈ U), moduleGerm A hy s = moduleGerm A hy t) : s = t := by
  choose W hw i j he using fun y : U ↦ moduleGerm_eq (h y.val y.property)
  exact local_eq A i (fun y hy ↦ ⟨⟨y,hy⟩,hw ⟨y,hy⟩⟩) s t he

theorem moduleStalkMap_comp (f : A ⟶ B) (g : B ⟶ C) (v : moduleStalk A x) :
    moduleStalkMap x (f ≫ g) v = moduleStalkMap x g (moduleStalkMap x f v) :=
  morph_comp (B := holomorphicFunctions E M) (p := x) f g v

theorem moduleStalkMap_zero (f : A ⟶ B) (g : B ⟶ C) (h : f ≫ g = 0) (v : moduleStalk A x) :
    moduleStalkMap x g (moduleStalkMap x f v) = 0 :=
  zero_morph (B := holomorphicFunctions E M) (p := x) (a := f) (b := g) h v

theorem mono_of_injective_moduleStalkMap (f : A ⟶ B)
    (hf : ∀ x, Injective (moduleStalkMap x f)) : Mono f := by
  constructor
  intro C a b hab
  ext U s
  apply eq_of_moduleGerm_eq
  intro y hy
  apply hf y
  rw [moduleStalkMap_germ,moduleStalkMap_germ]
  exact congrArg (moduleGerm B hy) (congrArg (fun q ↦ q.val.app U s) hab)

theorem exact_moduleStalkMap (x : M) (D : ShortComplex (SheafOfModules.{0}
    (holomorphicStructureSheaf E M))) (h : D.Exact) :
    Function.Exact (moduleStalkMap x D.f) (moduleStalkMap x D.g) := by
  intro z
  constructor
  · obtain ⟨U,_,hx,t,rfl⟩ := exists_moduleGerm z (show x ∈ (⊤ : Opens M) from trivial)
    rw [moduleStalkMap_germ]
    intro he
    obtain ⟨V,hv,i,hi⟩ := moduleGerm_eq_zero he
    have hd : action D.g V (rst D.X₂ i t) = 0 := (action_res D.g i t).trans hi
    obtain ⟨W,j,hw,s,hs⟩ := (Oka.Transfer.exact_iff D).mp h V _ hd x hv
    refine ⟨moduleGerm D.X₁ hw s, ?_⟩
    rw [moduleStalkMap_germ]
    change moduleGerm D.X₂ hw (action D.f W s) = _
    rw [hs,moduleGerm_res,moduleGerm_res]
  · rintro ⟨v,rfl⟩
    exact moduleStalkMap_zero D.f D.g D.zero v

theorem exact_cokernel_moduleStalkMap (x : M) (f : A ⟶ B) :
    Function.Exact (moduleStalkMap x f) (moduleStalkMap x (cokernel.π f)) :=
  fun z ↦ ⟨fun he ↦ germ_coker (B := holomorphicFunctions E M) (p := x) f z he, by
    rintro ⟨v,rfl⟩
    exact moduleStalkMap_zero f (cokernel.π f) (cokernel.condition f) v⟩

end ComplexGeometry
