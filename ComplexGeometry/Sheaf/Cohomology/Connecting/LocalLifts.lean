module

public import ANNS.ChapterII.CechDerivedBoundary

/-!
# Connecting maps and local lifts

The connecting map of a section depends only on the differences of its local lifts. If
sections of the last terms of two short exact sequences have lifts on the same cover
whose differences correspond under a map of the first terms, then this map carries one
connecting class to the other.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison

namespace ComplexGeometry

variable {X : TopCat.{0}} {T T' : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
  (hT : T.ShortExact) (hT' : T'.ShortExact) (j : T.X₁ ⟶ T'.X₁)

/-- Equality of connecting classes from local lifts, with cochains. -/
private theorem δ_eq_of_cochains {ι : Type} (U : ι → Opens X) (hU : iSup U = ⊤)
    (s : T.X₃.obj.obj (op ⊤)) (s' : T'.X₃.obj.obj (op ⊤)) (b : A T.X₂ U 0) (b' : A T'.X₂ U 0)
    (hb : cm U T.g 0 b = augmentation T.X₃ U s) (hb' : cm U T'.g 0 b' = augmentation T'.X₃ U s')
    (a : A T.X₁ U 1) (ha : cm U T.f 1 a = d T.X₂ U 0 b)
    (ha' : cm U T'.f 1 (cm U j 1 a) = d T'.X₂ U 0 b') :
    Sheaf.H.map j 1 (Sheaf.H.δ hT 0 1 rfl
      ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm s)) =
        Sheaf.H.δ hT' 0 1 rfl ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm s') := by
  have hd : d T.X₁ U 1 a = 0 := by
    have := hT.mono_f
    have hc : cm U T.f 2 (d T.X₁ U 1 a) = 0 := by
      rw [← d_cm,ha]
      exact coboundary_sq T.X₂.obj U 0 b
    funext t
    have : Mono (T.f.hom.app (op (meet U t))) := by
      have : Mono T.f.hom := (sheafToPresheaf _ _).map_mono T.f
      infer_instance
    apply (AddCommGrpCat.mono_iff_injective (T.f.hom.app (op (meet U t)))).mp this
    exact (congrFun hc t).trans (map_zero (T.f.hom.app (op (meet U t))).hom).symm
  have hd' : d T'.X₁ U 1 (cm U j 1 a) = 0 := by rw [d_cm,hd,map_zero]
  rw [← boundary_on_sections hT hU s b hb a hd ha,
    ← boundary_on_sections hT' hU s' b' hb' (cm U j 1 a) hd' ha',← kappa_natural,cl_cm]

/-- The cochain of degree zero given by sections on the members of the cover. -/
private def cochain {ι : Type} (U : ι → Opens X)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (b : ∀ i, F.obj.obj (op (U i))) :
    A F U 0 := fun t ↦
  res F.obj (show meet U t ≤ U (t 0) from fun _ hx ↦ hx 0) (b (t 0))

private theorem res_naturality {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (f : F ⟶ G) {V W : Opens X} (h : V ≤ W) (x : F.obj.obj (op W)) :
    f.hom.app (op V) (res F.obj h x) = res G.obj h (f.hom.app (op W) x) :=
  ConcreteCategory.congr_hom (f.hom.naturality (homOfLE h).op) x

private theorem d_cochain {ι : Type} (U : ι → Opens X)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (b : ∀ i, F.obj.obj (op (U i)))
    (t : Fin 2 → ι) : d F U 0 (cochain U F b) t =
      res F.obj (show meet U t ≤ U (t 0) ⊓ U (t 1) from fun _ hx ↦ ⟨hx 0,hx 1⟩)
        (res F.obj inf_le_right (b (t 1)) - res F.obj inf_le_left (b (t 0))) := by
  refine (coboundary_apply F.obj U 0 (cochain U F b) t).trans ?_
  rw [Fin.sum_univ_two,map_sub,res_res,res_res]
  have h₀ := res_res F.obj (meet_le U (Fin.succAbove (0 : Fin 2)) t)
    (show meet U (t ∘ Fin.succAbove 0) ≤ U (t 1) from fun _ hx ↦ hx 0) (b (t 1))
  have h₁ := res_res F.obj (meet_le U (Fin.succAbove (1 : Fin 2)) t)
    (show meet U (t ∘ Fin.succAbove 1) ≤ U (t 0) from fun _ hx ↦ hx 0) (b (t 0))
  refine (congrArg₂ (fun x y ↦ (-1 : ℤ) ^ 0 • x + (-1 : ℤ) ^ 1 • y) h₀ h₁).trans ?_
  rw [pow_zero,pow_one,one_smul,neg_one_smul,sub_eq_add_neg]

/-- Equality of connecting classes from local lifts with corresponding differences. On
`U i ⊓ U k` the difference is the lift on `U k` minus the lift on `U i`, for both
sequences. -/
theorem δ_eq_of_lifts {ι : Type} (U : ι → Opens X) (hU : iSup U = ⊤)
    (s : T.X₃.obj.obj (op ⊤)) (s' : T'.X₃.obj.obj (op ⊤))
    (b : ∀ i, T.X₂.obj.obj (op (U i))) (b' : ∀ i, T'.X₂.obj.obj (op (U i)))
    (hb : ∀ i, T.g.hom.app (op (U i)) (b i) = res T.X₃.obj le_top s)
    (hb' : ∀ i, T'.g.hom.app (op (U i)) (b' i) = res T'.X₃.obj le_top s')
    (h : ∀ i k, ∃ a : T.X₁.obj.obj (op (U i ⊓ U k)),
      T.f.hom.app (op (U i ⊓ U k)) a =
        res T.X₂.obj inf_le_right (b k) - res T.X₂.obj inf_le_left (b i) ∧
      T'.f.hom.app (op (U i ⊓ U k)) (j.hom.app (op (U i ⊓ U k)) a) =
        res T'.X₂.obj inf_le_right (b' k) - res T'.X₂.obj inf_le_left (b' i)) :
    Sheaf.H.map j 1 (Sheaf.H.δ hT 0 1 rfl
      ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm s)) =
        Sheaf.H.δ hT' 0 1 rfl ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm s') := by
  choose a ha ha' using h
  refine δ_eq_of_cochains hT hT' j U hU s s' (cochain U T.X₂ b) (cochain U T'.X₂ b') ?_ ?_
    (fun t ↦ res T.X₁.obj (show meet U t ≤ U (t 0) ⊓ U (t 1) from fun _ hx ↦ ⟨hx 0,hx 1⟩)
      (a (t 0) (t 1))) ?_ ?_
  · funext t
    refine (res_naturality T.g _ _).trans ((congrArg _ (hb (t 0))).trans ?_)
    exact res_res T.X₃.obj _ _ s
  · funext t
    refine (res_naturality T'.g _ _).trans ((congrArg _ (hb' (t 0))).trans ?_)
    exact res_res T'.X₃.obj _ _ s'
  · funext t
    exact (res_naturality T.f _ _).trans
      ((congrArg _ (ha (t 0) (t 1))).trans (d_cochain U T.X₂ b t).symm)
  · funext t
    refine (congrArg (T'.f.hom.app _) (res_naturality j _ _)).trans ?_
    exact (res_naturality T'.f _ _).trans
      ((congrArg _ (ha' (t 0) (t 1))).trans (d_cochain U T'.X₂ b' t).symm)

/-- The case of a cover by two open sets `U₀` and `U₁`. The differences are those of
the lift on `U₁` and the lift on `U₀`. -/
theorem δ_eq_of_two_lifts {U₀ U₁ : Opens X} (hU : U₀ ⊔ U₁ = ⊤)
    (s : T.X₃.obj.obj (op ⊤)) (s' : T'.X₃.obj.obj (op ⊤))
    (b₀ : T.X₂.obj.obj (op U₀)) (b₁ : T.X₂.obj.obj (op U₁))
    (b₀' : T'.X₂.obj.obj (op U₀)) (b₁' : T'.X₂.obj.obj (op U₁))
    (h₀ : T.g.hom.app (op U₀) b₀ = res T.X₃.obj le_top s)
    (h₁ : T.g.hom.app (op U₁) b₁ = res T.X₃.obj le_top s)
    (h₀' : T'.g.hom.app (op U₀) b₀' = res T'.X₃.obj le_top s')
    (h₁' : T'.g.hom.app (op U₁) b₁' = res T'.X₃.obj le_top s')
    (a : T.X₁.obj.obj (op (U₀ ⊓ U₁)))
    (ha : T.f.hom.app (op (U₀ ⊓ U₁)) a =
      res T.X₂.obj inf_le_right b₁ - res T.X₂.obj inf_le_left b₀)
    (ha' : T'.f.hom.app (op (U₀ ⊓ U₁)) (j.hom.app (op (U₀ ⊓ U₁)) a) =
      res T'.X₂.obj inf_le_right b₁' - res T'.X₂.obj inf_le_left b₀') :
    Sheaf.H.map j 1 (Sheaf.H.δ hT 0 1 rfl
      ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm s)) =
        Sheaf.H.δ hT' 0 1 rfl ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm s') := by
  let U : Bool → Opens X := fun i ↦ if i then U₁ else U₀
  have hs : iSup U = ⊤ := by
    rw [iSup_bool_eq]
    exact (sup_comm _ _).trans hU
  let b : ∀ i, T.X₂.obj.obj (op (U i)) := fun | false => b₀ | true => b₁
  let b' : ∀ i, T'.X₂.obj.obj (op (U i)) := fun | false => b₀' | true => b₁'
  refine δ_eq_of_lifts hT hT' j U hs s s' b b' ?_ ?_ ?_
  · rintro (_ | _)
    · exact h₀
    · exact h₁
  · rintro (_ | _)
    · exact h₀'
    · exact h₁'
  · have hd (i : Bool) : ∃ a : T.X₁.obj.obj (op (U i ⊓ U i)),
        T.f.hom.app (op (U i ⊓ U i)) a =
          res T.X₂.obj inf_le_right (b i) - res T.X₂.obj inf_le_left (b i) ∧
        T'.f.hom.app (op (U i ⊓ U i)) (j.hom.app (op (U i ⊓ U i)) a) =
          res T'.X₂.obj inf_le_right (b' i) - res T'.X₂.obj inf_le_left (b' i) :=
      ⟨0,by rw [map_zero]; exact (sub_self _).symm,
        by rw [map_zero,map_zero]; exact (sub_self _).symm⟩
    rintro (_ | _) (_ | _)
    · exact hd false
    · exact ⟨a,ha,ha'⟩
    · let i : U₁ ⊓ U₀ ≤ U₀ ⊓ U₁ := le_inf inf_le_right inf_le_left
      refine ⟨-res T.X₁.obj i a,?_,?_⟩
      · rw [map_neg,res_naturality T.f,ha,map_sub,neg_sub,res_res,res_res]
      · rw [map_neg,map_neg,res_naturality j,res_naturality T'.f,ha',map_sub,neg_sub,res_res,res_res]
    · exact hd true

/-- Two sections that differ by the image of a global section have the same connecting
class. -/
theorem δ_eq_of_sub (u v : T.X₃.obj.obj (op ⊤)) (b : T.X₂.obj.obj (op ⊤))
    (hb : T.g.hom.app (op ⊤) b = u - v) :
    Sheaf.H.δ hT 0 1 rfl ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm u) =
      Sheaf.H.δ hT 0 1 rfl ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm v) := by
  let hX := isTerminalTop (α := Opens X)
  have hd : Sheaf.H.δ hT 0 1 rfl ((Sheaf.H.equiv₀ _ hX).symm (T.g.hom.app (op ⊤) b)) = 0 := by
    rw [← Sheaf.H.equiv₀_symm_naturality]
    generalize (Sheaf.H.equiv₀ T.X₂ hX).symm b = x
    change (Abelian.Ext.comp x (Abelian.Ext.mk₀ T.g) (add_zero 0)).comp hT.extClass (zero_add 1) = 0
    rw [Abelian.Ext.comp_assoc_of_second_deg_zero,hT.comp_extClass,Abelian.Ext.comp_zero]
  rw [hb,map_sub,map_sub] at hd
  exact sub_eq_zero.mp hd

end ComplexGeometry
