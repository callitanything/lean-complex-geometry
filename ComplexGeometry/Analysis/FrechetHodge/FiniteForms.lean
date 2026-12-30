module

public import ComplexGeometry.Analysis.FrechetHodge.Dolbeault

/-!
# Finite products of smooth Dolbeault forms

Each parity uses indices `Fin (n+1)`; factors of degree above `n` are zero.
The individual form spaces need not be finite dimensional. The operator is
transported along the product equivalences, with its index unchanged.
-/

@[expose] public noncomputable section
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.FrechetHodge
open ComplexGeometry.FrechetOperator ComplexGeometry.DolIndex
open HolBundle.Presentation
set_option backward.isDefEq.respectTransparency false

namespace ComplexGeometry.DolCoordinates

variable {E E' G G' : Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup E'] [Module ℂ E'] [AddCommGroup G] [Module ℂ G]
  [AddCommGroup G'] [Module ℂ G']

/-- Transport of an operator with finite kernel and cokernel preserves its index. -/
theorem index_transport (f : E →ₗ[ℂ] G) (a : E' ≃ₗ[ℂ] E) (z : G ≃ₗ[ℂ] G')
    [FiniteDimensional ℂ f.ker] [FiniteDimensional ℂ (G ⧸ f.range)] :
    (z.toLinearMap.comp (f.comp a.toLinearMap)).index = f.index := by
  let : FiniteDimensional ℂ a.toLinearMap.ker := by
    rw [LinearMap.ker_eq_bot.mpr a.injective]
    infer_instance
  let : FiniteDimensional ℂ (E ⧸ a.toLinearMap.range) := by
    rw [LinearMap.range_eq_top.mpr a.surjective]
    infer_instance
  let : FiniteDimensional ℂ z.toLinearMap.ker := by
    rw [LinearMap.ker_eq_bot.mpr z.injective]
    infer_instance
  let : FiniteDimensional ℂ (G' ⧸ z.toLinearMap.range) := by
    rw [LinearMap.range_eq_top.mpr z.surjective]
    infer_instance
  let : FiniteDimensional ℂ (f.comp a.toLinearMap).ker := by
    let t : (f.comp a.toLinearMap).ker →ₗ[ℂ] f.ker := {
      toFun := fun x ↦ ⟨a x, x.property⟩
      map_add' := fun x y ↦ Subtype.ext (a.map_add x y)
      map_smul' := fun c x ↦ Subtype.ext (a.map_smul c x) }
    exact FiniteDimensional.of_injective t (by
      intro x y h
      apply Subtype.ext
      exact a.injective (congrArg Subtype.val h))
  let : FiniteDimensional ℂ (G ⧸ (f.comp a.toLinearMap).range) := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr a.surjective, Submodule.map_top]
    infer_instance
  rw [LinearMap.index_comp, LinearMap.index_comp]
  simp

end ComplexGeometry.DolCoordinates

namespace ComplexGeometry.DolFinite

variable {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
variable (k : ℕ)

def restrictProduct (hz : ∀ i, k ≤ i → Subsingleton (V i)) :
    (∀ i, V i) ≃ₗ[ℂ] (∀ i : Fin k, V i) where
  toFun x i := x i
  invFun x i := if h : i < k then x ⟨i,h⟩ else 0
  left_inv x := by
    funext i
    change (if hi : i < k then x i else 0) = x i
    split_ifs with hi
    · rfl
    · let := hz i (Nat.le_of_not_gt hi)
      exact Subsingleton.elim _ _
  right_inv x := by funext i; simp
  map_add' x y := by ext i; rfl
  map_smul' a x := by ext i; rfl

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
variable {n r : ℕ} {A : Atlas X}
variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  [TopologicalSpace (Bundle.TotalSpace (ANNS.ChapterIII.ComplexTangent.H r) W)]
variable {P : HolBundle.Presentation A W r} {b : A.Pure n}
variable (g : Fundamental.Metric b) (h : P.Metric) (p : ℕ)

theorem stage_subsingleton (q : ℕ) (hq : n < q) :
    Subsingleton (F (complex g h p) q) := by
  have : Subsingleton (P.Form ⊤ p q) := ⟨fun x y ↦
    (Hodge.form_excess b (Or.inr hq) x).trans (Hodge.form_excess b (Or.inr hq) y).symm⟩
  exact ((FormTopology.canonical P).readForm p q).injective.subsingleton

def evenFinite : EvenForms (complex g h p) ≃ₗ[ℂ]
    (∀ i : Fin (n+1), F (complex g h p) (evenDegree i)) :=
  restrictProduct (n+1) (fun i hi ↦ stage_subsingleton g h p _ (by rw [evenDegree_eq]; omega))

def oddFinite : OddForms (complex g h p) ≃ₗ[ℂ]
    (∀ i : Fin (n+1), F (complex g h p) (evenDegree i + 1)) :=
  restrictProduct (n+1) (fun i hi ↦ stage_subsingleton g h p _ (by rw [evenDegree_eq]; omega))


/-- Extract even smooth forms in degrees `2*i` from the full product. -/
def evenFormEquiv : EvenForms (complex g h p) ≃ₗ[ℂ]
    (∀ i : Fin (n+1), P.Form ⊤ p (evenDegree i)) :=
  (evenFinite g h p).trans (LinearEquiv.piCongrRight fun i ↦
    (FormTopology.canonical P).readForm p (evenDegree i))

/-- Extract odd smooth forms in degrees `2*i+1` from the full product. -/
def oddFormEquiv : OddForms (complex g h p) ≃ₗ[ℂ]
    (∀ i : Fin (n+1), P.Form ⊤ p (evenDegree i+1)) :=
  (oddFinite g h p).trans (LinearEquiv.piCongrRight fun i ↦
    (FormTopology.canonical P).readForm p (evenDegree i+1))

theorem evenFormEquiv_apply (u : EvenForms (complex g h p)) (i : Fin (n+1)) :
    evenFormEquiv g h p u i = (FormTopology.canonical P).readForm p (evenDegree i) (u i) := rfl

theorem oddFormEquiv_apply (u : OddForms (complex g h p)) (i : Fin (n+1)) :
    oddFormEquiv g h p u i = (FormTopology.canonical P).readForm p (evenDegree i+1) (u i) := rfl

def finiteOperator := (oddFinite g h p).toLinearMap.comp
  ((operator (complex g h p)).comp (evenFinite g h p).symm.toLinearMap)

theorem finiteOperator_apply (u : ∀ i : Fin (n+1), F (complex g h p) (evenDegree i))
    (i : Fin (n+1)) :
    finiteOperator g h p u i = operator (complex g h p) ((evenFinite g h p).symm u) i := rfl


theorem finiteOperator_index : (finiteOperator g h p).index = (operator (complex g h p)).index := by
  let : FiniteDimensional ℂ (operator (complex g h p)).ker := kernel_finite g h p
  let : FiniteDimensional ℂ (OddForms (complex g h p) ⧸ (operator (complex g h p)).range) :=
    cokernel_finite g h p
  exact DolCoordinates.index_transport _ (evenFinite g h p).symm (oddFinite g h p)



/-- The transported operator on a finite product of smooth form spaces. -/
def finiteFormOperator : (∀ i : Fin (n+1), P.Form ⊤ p (evenDegree i)) →ₗ[ℂ]
    (∀ i : Fin (n+1), P.Form ⊤ p (evenDegree i+1)) :=
  (oddFormEquiv g h p).toLinearMap.comp
    ((operator (complex g h p)).comp (evenFormEquiv g h p).symm.toLinearMap)

theorem finiteFormOperator_eq : finiteFormOperator g h p = finiteOperator g h p := rfl

theorem finiteFormOperator_index :
    (finiteFormOperator g h p).index = (operator (complex g h p)).index := by
  rw [finiteFormOperator_eq, finiteOperator_index]

theorem evenFinite_apply (u : EvenForms (complex g h p)) (i : Fin (n+1)) :
    evenFinite g h p u i = u i := rfl

theorem oddFinite_apply (u : OddForms (complex g h p)) (i : Fin (n+1)) :
    oddFinite g h p u i = u i := rfl


theorem finiteOperator_interior (u : ∀ i : Fin (n+1), F (complex g h p) (evenDegree i))
    (i : Fin (n+1)) (hi : i.val + 1 < n+1) :
    finiteOperator g h p u i =
      (complex g h p).d (evenDegree i) (u i) +
      (complex g h p).b (evenDegree i + 1) (u ⟨i.val+1,hi⟩) := by
  have hi0 : i.val ≤ n := by omega
  have hi1 : i.val < n := by omega
  simp [finiteOperator, evenFinite, oddFinite, restrictProduct,
    ComplexGeometry.FrechetOperator.operator, hi0, hi1]

theorem finiteOperator_last (u : ∀ i : Fin (n+1), F (complex g h p) (evenDegree i))
    (i : Fin (n+1)) (hi : i.val = n) :
    finiteOperator g h p u i =
      (complex g h p).d (evenDegree i) (u i) := by
  simp [finiteOperator, evenFinite, oddFinite, restrictProduct, ComplexGeometry.FrechetOperator.operator, hi]


/-- Above the top degree the incoming adjoint term vanishes. -/
theorem finiteOperator_top (u : ∀ i : Fin (n+1), F (complex g h p) (evenDegree i))
    (i : Fin (n+1)) (hi : n < evenDegree (i.val+1)) :
    finiteOperator g h p u i = (complex g h p).d (evenDegree i) (u i) := by
  have hz := stage_subsingleton g h p (evenDegree (i.val+1)) hi
  have hu : (evenFinite g h p).symm u (i.val+1) = 0 := Subsingleton.elim _ _
  have he : (evenFinite g h p).symm u i = u i :=
    congrFun ((evenFinite g h p).apply_symm_apply u) i
  rw [finiteOperator_apply]
  change (complex g h p).d (evenDegree i) ((evenFinite g h p).symm u i) +
    (complex g h p).b (evenDegree i+1) ((evenFinite g h p).symm u (i.val+1)) = _
  rw [hu, map_zero, add_zero, he]

theorem finiteOperator_dim_zero (hn : n = 0) : finiteOperator g h p = 0 := by
  apply LinearMap.ext
  intro u
  funext i
  have ht : n < evenDegree i + 1 := by rw [evenDegree_eq]; omega
  let := stage_subsingleton g h p (evenDegree i + 1) ht
  exact Subsingleton.elim _ _

end ComplexGeometry.DolFinite
