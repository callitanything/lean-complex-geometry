module

public import ComplexGeometry.Topology.Homology.MayerVietoris.CoverBoundary
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Category.ModuleCat.Biproducts

/-!
# Exactness on rational homology for an open cover by two sets

Use the negative sign of the second projection in the map from the
intersection to express a relation as equality of two images.
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open CategoryTheory AlgebraicTopology
open CategoryTheory.Limits

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {U V : Set X}
  (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ)

namespace RationalHomology
set_option backward.isDefEq.respectTransparency false

include hU hV hc

theorem coverBoundary_eq_zero_iff (z : RationalHomology X 1) :
    coverBoundary hU hV hc z = 0 ↔
      ∃ (u : RationalHomology U 1) (v : RationalHomology V 1),
        map (ContinuousMap.subtypeVal U) 1 u + map (ContinuousMap.subtypeVal V) 1 v = z := by
  let R := ModuleCat.of ℚ ℚ
  let M : ModuleCat ℚ := (TopCat.toSSet.obj (TopCat.of U)).homology R 1
  let N : ModuleCat ℚ := (TopCat.toSSet.obj (TopCat.of V)).homology R 1
  let F := SSet.mayerVietorisFromBiprod R
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) 1
  have hex := (ShortComplex.moduleCat_exact_iff _).mp
    (TopCat.mayerVietoris_exact₃ (X := TopCat.of X) R hU hV hc 1 0)
  have hF (u : RationalHomology U 1) (v : RationalHomology V 1) :
      F ((biprod.inl : M ⟶ M ⊞ N) u + (biprod.inr : N ⟶ M ⊞ N) v) =
        map (ContinuousMap.subtypeVal U) 1 u + map (ContinuousMap.subtypeVal V) 1 v := by
    have hl := ConcreteCategory.congr_hom (SSet.inl_mayerVietorisFromBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) 1) u
    have hr := ConcreteCategory.congr_hom (SSet.inr_mayerVietorisFromBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) 1) v
    change F ((biprod.inl : M ⟶ M ⊞ N) u) = map (ContinuousMap.subtypeVal U) 1 u at hl
    change F ((biprod.inr : N ⟶ M ⊞ N) v) = map (ContinuousMap.subtypeVal V) 1 v at hr
    simp only [map_add, hl, hr]
  constructor
  · intro hz
    obtain ⟨a, ha⟩ := hex z hz
    refine ⟨(biprod.fst : M ⊞ N ⟶ M) a, (biprod.snd : M ⊞ N ⟶ N) a, ?_⟩
    rw [← hF, ModuleCat.biprod_inl_fst_add_inr_snd_apply]
    exact ha
  · rintro ⟨u, v, huv⟩
    rw [← huv, ← hF]
    have hz := ConcreteCategory.congr_hom
      (TopCat.mayerVietorisFromBiprod_δ (X := TopCat.of X) R hU hV hc 1 0)
      ((biprod.inl : M ⟶ M ⊞ N) u + (biprod.inr : N ⟶ M ⊞ N) v)
    change coverBoundary hU hV hc
      (F ((biprod.inl : M ⟶ M ⊞ N) u + (biprod.inr : N ⟶ M ⊞ N) v)) = 0 at hz
    exact hz

theorem eq_of_cover_iff (n : ℕ) (u : RationalHomology U n) (v : RationalHomology V n) :
    map (ContinuousMap.subtypeVal U) n u = map (ContinuousMap.subtypeVal V) n v ↔
      ∃ w : RationalHomology ↥(U ∩ V) n,
        map (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U)) n w = u ∧
        map (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V)) n w = v := by
  let R := ModuleCat.of ℚ ℚ
  let M : ModuleCat ℚ := (TopCat.toSSet.obj (TopCat.of U)).homology R n
  let N : ModuleCat ℚ := (TopCat.toSSet.obj (TopCat.of V)).homology R n
  let F := SSet.mayerVietorisToBiprod R
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U))))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V)))) n
  let G := SSet.mayerVietorisFromBiprod R
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) n
  have hex := (ShortComplex.moduleCat_exact_iff _).mp
    (TopCat.mayerVietoris_exact₂ (X := TopCat.of X) R hU hV hc n)
  have hF (w : RationalHomology ↥(U ∩ V) n) :
      (biprod.fst : M ⊞ N ⟶ M) (F w) = map (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U)) n w ∧
      (biprod.snd : M ⊞ N ⟶ N) (F w) = -map (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V)) n w := by
    constructor
    · rw [← ConcreteCategory.comp_apply, SSet.mayerVietorisToBiprod_fst]
      rfl
    · rw [← ConcreteCategory.comp_apply, SSet.mayerVietorisToBiprod_snd]
      rfl
  have hG (a : RationalHomology U n) (b : RationalHomology V n) :
      G ((biprod.inl : M ⟶ M ⊞ N) a + (biprod.inr : N ⟶ M ⊞ N) b) =
        map (ContinuousMap.subtypeVal U) n a + map (ContinuousMap.subtypeVal V) n b := by
    have hl := ConcreteCategory.congr_hom (SSet.inl_mayerVietorisFromBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) n) a
    have hr := ConcreteCategory.congr_hom (SSet.inr_mayerVietorisFromBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) n) b
    change G ((biprod.inl : M ⟶ M ⊞ N) a) = map (ContinuousMap.subtypeVal U) n a at hl
    change G ((biprod.inr : N ⟶ M ⊞ N) b) = map (ContinuousMap.subtypeVal V) n b at hr
    simp only [map_add, hl, hr]
  constructor
  · intro huv
    have hz : G ((biprod.inl : M ⟶ M ⊞ N) u + (biprod.inr : N ⟶ M ⊞ N) (-v)) = 0 := by
      rw [hG, map_neg, ← sub_eq_add_neg, sub_eq_zero]
      exact huv
    obtain ⟨w, hw⟩ := hex _ hz
    refine ⟨w, ?_⟩
    have hp := congrArg (biprod.fst : M ⊞ N ⟶ M) hw
    have hq := congrArg (biprod.snd : M ⊞ N ⟶ N) hw
    simp only [map_add, ModuleCat.biprod_inl_fst_apply, ModuleCat.biprod_inr_fst_apply,
      add_zero, ModuleCat.biprod_inl_snd_apply, ModuleCat.biprod_inr_snd_apply, zero_add] at hp hq
    exact ⟨(hF w).1.symm.trans hp, neg_injective ((hF w).2.symm.trans hq)⟩
  · rintro ⟨w, rfl, rfl⟩
    have hz := ShortComplex.moduleCat_zero_apply
      (ShortComplex.mk _ _ (SSet.mayerVietorisToBiprod_fromBiprod R
        ((TopCat.commSq_ofHom_inter U V).map TopCat.toSSet) n)) w
    change G (F w) = 0 at hz
    rw [← ModuleCat.biprod_inl_fst_add_inr_snd_apply (F w), hG, (hF w).1, (hF w).2,
      map_neg, ← sub_eq_add_neg, sub_eq_zero] at hz
    exact hz

end RationalHomology

end ComplexGeometry
