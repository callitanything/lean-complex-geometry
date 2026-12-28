module

public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Actions of natural endomorphisms on right derived functors
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ComplexGeometry

universe v u v' u'

open HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  (η : 𝟭 C ⟶ 𝟭 C)

theorem homologyMap_eq_of_natural_end {K : CochainComplex C ℕ}
    (φ : K ⟶ K) (n : ℕ) (h : φ.f n = η.app (K.X n)) :
    homologyMap φ n = η.app (K.homology n) := by
  have he : cyclesMap φ n = η.app (K.cycles n) := by
    apply (cancel_mono (K.iCycles n)).mp
    rw [cyclesMap_i, h]
    exact η.naturality (K.iCycles n)
  apply (cancel_epi (K.homologyπ n)).mp
  rw [homologyπ_naturality, he]
  exact (η.naturality (K.homologyπ n)).symm

variable [EnoughInjectives C] (θ : 𝟭 D ⟶ 𝟭 D)
  (F : C ⥤ D) [F.Additive]

theorem rightDerived_map_natural_end
    (h : ∀ A, F.map (η.app A) = θ.app (F.obj A)) (A : C) (n : ℕ) :
    (F.rightDerived n).map (η.app A) = θ.app ((F.rightDerived n).obj A) := by
  let J := injectiveResolution A
  let φ : J.cocomplex ⟶ J.cocomplex := {
    f := fun i ↦ η.app (J.cocomplex.X i)
    comm' := fun i j _ ↦ (η.naturality (J.cocomplex.d i j)).symm }
  have hφ : J.ι.f 0 ≫ φ.f 0 = η.app A ≫ J.ι.f 0 :=
    η.naturality (J.ι.f 0)
  let e := J.isoRightDerivedObj F n
  apply (cancel_mono e.hom).mp
  have he := InjectiveResolution.isoRightDerivedObj_hom_naturality (η.app A) J J φ hφ F n
  have hm := homologyMap_eq_of_natural_end θ
    ((F.mapHomologicalComplex _).map φ) n (h (J.cocomplex.X n))
  exact he.trans ((congrArg (e.hom ≫ ·) hm).trans (θ.naturality e.hom))

end ComplexGeometry
