module

public import ANNS.ChapterII.ResolutionSignCanonical

/-!
# Iterated connecting maps of an acyclic resolution

A resolution is cut into short exact sequences of cycles. The connecting maps of
these sequences send a section of the cycles in degree `q` to a class of degree
`q` of the resolved object. The comparison of derived functors with the
cohomology of the resolution sends this class to the class of the section times
the sign `(-1)^(q(q+1)/2)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open ANNS.ChapterII ANNS.ChapterII.ResolutionCycles ANNS.ChapterII.ResolutionSign

namespace ComplexGeometry.ResolutionBoundary

universe u v w z

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type w} [Category.{z} D] [Abelian D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
  {K : CochainComplex C ℕ} {A : C} {a : A ⟶ K.X 0}

/-- The iterated connecting map from sections of cycles in degree `j`. -/
def iterate (he : ∀ i, K.ExactAt (i + 1)) : ∀ (n i j : ℕ), i + n = j →
    (F.obj (K.cycles j) ⟶ (F.rightDerived n).obj (K.cycles i))
  | 0, i, _, rfl => F.toRightDerivedZero.app (K.cycles i)
  | n + 1, i, j, e => iterate he n (i + 1) j (by omega) ≫
      derivedBoundary F (row_shortExact K i (he i)) n

variable [PreservesFiniteLimits F] (h : IsAcyclicResolution F K a)

theorem iterate_unsigned (n : ℕ) : ∀ (i j : ℕ) (e : i + n = j),
    iterate F h.exact (n + 1) i (j + 1) (by omega) ≫ unsigned F h n i j e =
      (cyclesComparison F K (j + 1)).hom ≫ (applied F K).homologyπ (j + 1) := by
  induction n with
  | zero =>
    intro i j e
    subst e
    have hc : iterate F h.exact 1 i (i + 1) (by omega) =
        (cyclesComparison F K (i + 1)).hom ≫ connecting F K i (h.exact i) := by
      let z : F.obj (K.cycles (i + 1)) ⟶ (F.rightDerived 1).obj (K.cycles i) :=
        connectingZero F (row_shortExact K i (h.exact i))
      have hz : iterate F h.exact 1 i (i + 1) (by omega) = z := rfl
      exact hz.trans (Iso.hom_inv_id_assoc (cyclesComparison F K (i + 1)) z).symm
    exact (congrArg (· ≫ unsigned F h 0 i i rfl) hc).trans ((Category.assoc _ _ _).trans
      (congrArg ((cyclesComparison F K (i + 1)).hom ≫ ·) (unsigned_zero F h i)))
  | succ n ih =>
    intro i j e
    have hs := unsigned_succ F h n i j e
    exact (Category.assoc _ _ _).trans
      ((congrArg (iterate F h.exact (n + 1) (i + 1) (j + 1) (by omega) ≫ ·) hs).trans
        (ih (i + 1) j (by omega)))

/-- The class obtained by iterated connecting maps, in the cohomology of the
resolution. -/
theorem iterate_canonical (q : ℕ) :
    iterate F h.exact q 0 q (Nat.zero_add q) ≫
      (F.rightDerived q).map (h.augmentation F).inv ≫ (canonical F h q).hom =
        sign q • ((cyclesComparison F K q).hom ≫ (applied F K).homologyπ q) := by
  cases q with
  | zero =>
    have hn : F.toRightDerivedZero.app (K.cycles 0) ≫
        (F.rightDerived 0).map (h.augmentation F).inv =
          F.map (h.augmentation F).inv ≫ F.toRightDerivedZero.app A :=
      (F.toRightDerivedZero.naturality (h.augmentation F).inv).symm
    rw [show sign 0 = 1 from rfl,one_smul,← Category.assoc]
    refine (congrArg (· ≫ (canonical F h 0).hom) hn).trans ?_
    rw [Category.assoc,zero_compare,← Category.assoc,← F.map_comp,Iso.inv_hom_id,F.map_id,
      Category.id_comp]
  | succ n =>
    let u := unsigned F h n 0 n (Nat.zero_add n)
    let G := F.rightDerived (n + 1)
    have h₁ : G.map (h.augmentation F).inv ≫ G.map (h.augmentation F).hom = 𝟙 _ := by
      rw [← G.map_comp,Iso.inv_hom_id,G.map_id]
    have h₂ : G.map (h.augmentation F).inv ≫ (canonical F h (n + 1)).hom = sign (n + 1) • u := by
      rw [positive_compare]
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (fun w ↦ w ≫ (sign (n + 1) • u)) h₁).trans (Category.id_comp _)
    exact (congrArg (iterate F h.exact (n + 1) 0 (n + 1) (Nat.zero_add _) ≫ ·) h₂).trans
      ((Preadditive.comp_zsmul _ _ _).trans
        (congrArg (sign (n + 1) • ·) (iterate_unsigned F h n 0 n (Nat.zero_add n))))

end ComplexGeometry.ResolutionBoundary
