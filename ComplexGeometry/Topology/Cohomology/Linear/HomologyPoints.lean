module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap
public import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Maps on rational homology in degree zero

Pointwise paths suffice. They need not vary continuously with the point.
-/

public section

open Filter Function Set
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Topology

namespace ComplexGeometry

namespace RationalHomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem map_zero_eq_of_joined (f g : C(X, Y)) (h : ∀ x, Joined (f x) (g x)) :
    map f 0 = map g 0 := by
  let R := ModuleCat.of ℚ ℚ
  let H := (singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj R
  have he : H.map (TopCat.ofHom f) = H.map (TopCat.ofHom g) := by
    apply (cancel_epi ((TopCat.of X).singularHomology₀Iso R).inv).mp
    apply Sigma.hom_ext
    intro i
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective i
    have hx : TauCeti.singularHomology₀Section (X := TopCat.of Y) R (f x) =
        TauCeti.singularHomology₀Section (X := TopCat.of Y) R (g x) := by
      apply (cancel_mono ((TopCat.of Y).singularHomology₀Iso R).hom).mp
      rw [TauCeti.singularHomology₀Section_singularHomology₀Iso_hom,
        TauCeti.singularHomology₀Section_singularHomology₀Iso_hom]
      obtain ⟨p⟩ := h x
      rw [ZerothHomotopy.sound p]
    rw [← TauCeti.singularHomology₀Section_singularHomology₀Iso_hom
      (X := TopCat.of X) R x]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    change TauCeti.singularHomology₀Section (X := TopCat.of X) R x ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj R).map (TopCat.ofHom f) =
      TauCeti.singularHomology₀Section (X := TopCat.of X) R x ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj R).map (TopCat.ofHom g)
    rw [TauCeti.singularHomology₀Section_naturality,
      TauCeti.singularHomology₀Section_naturality]
    exact hx
  exact congrArg ModuleCat.Hom.hom he

theorem injective_map_zero_of_joined (p : C(X, Y)) (s : C(Y, X))
    (h : ∀ x, Joined (s (p x)) x) : Function.Injective (map p 0) := by
  have he := map_zero_eq_of_joined (s.comp p) (ContinuousMap.id X) h
  intro a b hab
  let H := (singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  have hcomp (z : RationalHomology X 0) : map (s.comp p) 0 z = map s 0 (map p 0 z) := by
    exact ConcreteCategory.congr_hom (H.map_comp (TopCat.ofHom p) (TopCat.ofHom s)) z
  have hid (z : RationalHomology X 0) : map (ContinuousMap.id X) 0 z = z := by
    exact ConcreteCategory.congr_hom (H.map_id (TopCat.of X)) z
  have hh : map (s.comp p) 0 a = map (s.comp p) 0 b := by
    rw [hcomp, hcomp, hab]
  rw [he, hid, hid] at hh
  exact hh

end RationalHomology

end ComplexGeometry
