module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Anticommutation of two connecting classes

A diagram with three short exact rows and three short exact columns gives two
extensions of degree two from the last corner to the first. They add up to zero.
The proof uses the kernel `N` of the map from the middle to the last corner. It
is an extension of the sum of the two other corners by the first corner.
Tau Ceti has the analogous rule for the homology of complexes. It is not
vendored, and it does not speak of extension classes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace ComplexGeometry.NineDiagram

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] (D : ShortComplex (ShortComplex C))

/-- The map from the middle to the last corner. -/
noncomputable def diagonal : D.X₂.X₂ ⟶ D.X₃.X₃ := D.X₂.g ≫ D.g.τ₃

theorem diagonal_eq : diagonal D = D.g.τ₂ ≫ D.X₃.g := D.g.comm₂₃.symm

/-- The short complex from the kernel of the diagonal map. -/
noncomputable def outer : ShortComplex C :=
  ShortComplex.mk (kernel.ι (diagonal D)) (diagonal D) (kernel.condition _)

theorem zero₁ : D.f.τ₁ ≫ D.g.τ₁ = 0 := congrArg ShortComplex.Hom.τ₁ D.zero
theorem zero₂ : D.f.τ₂ ≫ D.g.τ₂ = 0 := congrArg ShortComplex.Hom.τ₂ D.zero
theorem zero₃ : D.f.τ₃ ≫ D.g.τ₃ = 0 := congrArg ShortComplex.Hom.τ₃ D.zero

/-- The three columns. -/
abbrev column₁ : ShortComplex C := ShortComplex.mk D.f.τ₁ D.g.τ₁ (zero₁ D)
abbrev column₂ : ShortComplex C := ShortComplex.mk D.f.τ₂ D.g.τ₂ (zero₂ D)
abbrev column₃ : ShortComplex C := ShortComplex.mk D.f.τ₃ D.g.τ₃ (zero₃ D)

variable {D}
variable (hr₁ : D.X₁.ShortExact) (hr₂ : D.X₂.ShortExact) (hr₃ : D.X₃.ShortExact)
  (hc₁ : (column₁ D).ShortExact) (hc₂ : (column₂ D).ShortExact) (hc₃ : (column₃ D).ShortExact)

include hr₂ hc₃ in
theorem outer_shortExact : (outer D).ShortExact := by
  have := hr₂.epi_g
  have := hc₃.epi_g
  have : Epi (diagonal D) := epi_comp _ _
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _)
    (by unfold outer; infer_instance) this

/-- The map from the kernel to the first entry of the last row. -/
noncomputable def toRow : kernel (diagonal D) ⟶ D.X₃.X₁ :=
  have := hr₃.mono_f
  hr₃.exact.lift (kernel.ι (diagonal D) ≫ D.g.τ₂) (by
    rw [Category.assoc,← diagonal_eq,kernel.condition])

theorem toRow_f : toRow hr₃ ≫ D.X₃.f = kernel.ι (diagonal D) ≫ D.g.τ₂ :=
  have := hr₃.mono_f
  hr₃.exact.lift_f _ _

/-- The map from the kernel to the last entry of the first row. -/
noncomputable def toColumn : kernel (diagonal D) ⟶ D.X₁.X₃ :=
  have := hc₃.mono_f
  hc₃.exact.lift (kernel.ι (diagonal D) ≫ D.X₂.g) (by
    rw [Category.assoc]
    exact kernel.condition _)

theorem toColumn_f : toColumn hc₃ ≫ D.f.τ₃ = kernel.ι (diagonal D) ≫ D.X₂.g :=
  have := hc₃.mono_f
  hc₃.exact.lift_f _ _

variable (D) in
/-- The first corner in the kernel. -/
noncomputable def corner : D.X₁.X₁ ⟶ kernel (diagonal D) :=
  kernel.lift _ (D.f.τ₁ ≫ D.X₂.f) (by
    rw [diagonal,Category.assoc,← Category.assoc D.X₂.f,D.X₂.zero,zero_comp,comp_zero])

theorem corner_ι : corner D ≫ kernel.ι (diagonal D) = D.f.τ₁ ≫ D.X₂.f := kernel.lift_ι _ _ _

/-- The kernel as an extension of the two other corners by the first one. -/
noncomputable def inner : ShortComplex C :=
  ShortComplex.mk (corner D) (biprod.lift (toRow hr₃) (toColumn hc₃)) (by
    have := hr₃.mono_f
    have := hc₃.mono_f
    ext
    · rw [Category.assoc,biprod.lift_fst,zero_comp,← cancel_mono D.X₃.f,Category.assoc,toRow_f,
        ← Category.assoc,corner_ι,Category.assoc,← D.g.comm₁₂,← Category.assoc,zero₁,zero_comp]
    · rw [Category.assoc,biprod.lift_snd,zero_comp,← cancel_mono D.f.τ₃,Category.assoc,toColumn_f,
        ← Category.assoc,corner_ι,Category.assoc,D.X₂.zero,comp_zero,zero_comp])

variable (D) in
/-- The first entry of the middle row in the kernel. -/
noncomputable def fromRow : D.X₂.X₁ ⟶ kernel (diagonal D) :=
  kernel.lift _ D.X₂.f (by rw [diagonal,← Category.assoc,D.X₂.zero,zero_comp])

variable (D) in
/-- The first entry of the middle column in the kernel. -/
noncomputable def fromColumn : D.X₁.X₂ ⟶ kernel (diagonal D) :=
  kernel.lift _ D.f.τ₂ (by rw [diagonal_eq,← Category.assoc,zero₂,zero_comp])

theorem fromRow_ι : fromRow D ≫ kernel.ι (diagonal D) = D.X₂.f := kernel.lift_ι _ _ _
theorem fromColumn_ι : fromColumn D ≫ kernel.ι (diagonal D) = D.f.τ₂ := kernel.lift_ι _ _ _

theorem corner_fromRow : corner D = D.f.τ₁ ≫ fromRow D := by
  rw [← cancel_mono (kernel.ι (diagonal D)),Category.assoc,fromRow_ι,corner_ι]

theorem corner_fromColumn : corner D = D.X₁.f ≫ fromColumn D := by
  rw [← cancel_mono (kernel.ι (diagonal D)),Category.assoc,fromColumn_ι,corner_ι,D.f.comm₁₂]

theorem fromRow_lift : fromRow D ≫ biprod.lift (toRow hr₃) (toColumn hc₃) =
    D.g.τ₁ ≫ biprod.inl := by
  have := hr₃.mono_f
  have := hc₃.mono_f
  ext
  · rw [Category.assoc,Category.assoc,biprod.lift_fst,biprod.inl_fst,Category.comp_id,
      ← cancel_mono D.X₃.f,Category.assoc,toRow_f,← Category.assoc,fromRow_ι,D.g.comm₁₂]
  · rw [Category.assoc,Category.assoc,biprod.lift_snd,biprod.inl_snd,comp_zero,
      ← cancel_mono D.f.τ₃,Category.assoc,toColumn_f,← Category.assoc,fromRow_ι,D.X₂.zero,zero_comp]

theorem fromColumn_lift : fromColumn D ≫ biprod.lift (toRow hr₃) (toColumn hc₃) =
    D.X₁.g ≫ biprod.inr := by
  have := hr₃.mono_f
  have := hc₃.mono_f
  ext
  · rw [Category.assoc,Category.assoc,biprod.lift_fst,biprod.inr_fst,comp_zero,
      ← cancel_mono D.X₃.f,Category.assoc,toRow_f,← Category.assoc,fromColumn_ι,zero₂,zero_comp]
  · rw [Category.assoc,Category.assoc,biprod.lift_snd,biprod.inr_snd,Category.comp_id,
      ← cancel_mono D.f.τ₃,Category.assoc,toColumn_f,← Category.assoc,fromColumn_ι,D.f.comm₂₃]

include hr₁ hr₂ hc₁ hc₂ in
theorem inner_shortExact : (inner hr₃ hc₃).ShortExact := by
  have := hr₁.mono_f
  have := hr₂.mono_f
  have := hr₁.epi_g
  have : Mono D.f.τ₁ := hc₁.mono_f
  have : Mono D.f.τ₂ := hc₂.mono_f
  have : Mono D.f.τ₃ := hc₃.mono_f
  have : Epi D.g.τ₁ := hc₁.epi_g
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x' hx'
    let x : A ⟶ kernel (diagonal D) := x'
    have hx : x ≫ biprod.lift (toRow hr₃) (toColumn hc₃) = 0 := hx'
    have hx₁ : x ≫ toRow hr₃ = 0 := by
      rw [← biprod.lift_fst (toRow hr₃) (toColumn hc₃),← Category.assoc,hx,zero_comp]
    have hx₂ : x ≫ toColumn hc₃ = 0 := by
      rw [← biprod.lift_snd (toRow hr₃) (toColumn hc₃),← Category.assoc,hx,zero_comp]
    have hy : (x ≫ kernel.ι (diagonal D)) ≫ D.g.τ₂ = 0 := by
      rw [Category.assoc,← toRow_f hr₃,← Category.assoc,hx₁,zero_comp]
    let y : A ⟶ D.X₁.X₂ := hc₂.exact.lift (x ≫ kernel.ι (diagonal D)) hy
    have hyf : y ≫ D.f.τ₂ = x ≫ kernel.ι (diagonal D) := hc₂.exact.lift_f _ hy
    have hz : y ≫ D.X₁.g = 0 := by
      rw [← cancel_mono D.f.τ₃,Category.assoc,← D.f.comm₂₃,← Category.assoc,hyf,zero_comp,
        Category.assoc,← toColumn_f hc₃,← Category.assoc,hx₂,zero_comp]
    refine ⟨A,𝟙 A,inferInstance,hr₁.exact.lift y hz,?_⟩
    have h : x = hr₁.exact.lift y hz ≫ corner D := by
      rw [← cancel_mono (kernel.ι (diagonal D)),Category.assoc,corner_ι,D.f.comm₁₂,
        ← Category.assoc,hr₁.exact.lift_f,hyf]
    exact (Category.id_comp x).trans h
  · have h : Mono (corner D ≫ kernel.ι (diagonal D)) := by
      rw [corner_ι]
      infer_instance
    exact mono_of_mono (corner D) (kernel.ι (diagonal D))
  · have h : biprod.desc (fromRow D) (fromColumn D) ≫ biprod.lift (toRow hr₃) (toColumn hc₃) =
        biprod.map D.g.τ₁ D.X₁.g := by
      apply biprod.hom_ext'
      · rw [← Category.assoc,biprod.inl_desc,fromRow_lift,biprod.inl_map]
      · rw [← Category.assoc,biprod.inr_desc,fromColumn_lift,biprod.inr_map]
    have he : Epi (biprod.map D.g.τ₁ D.X₁.g) := inferInstance
    have : Epi (biprod.desc (fromRow D) (fromColumn D) ≫
        biprod.lift (toRow hr₃) (toColumn hc₃)) := h ▸ he
    exact epi_of_epi (biprod.desc (fromRow D) (fromColumn D))
      (biprod.lift (toRow hr₃) (toColumn hc₃))

include hr₂ hc₂ in
/-- The two extensions of degree two add up to zero. -/
theorem extClass_anticomm [HasExt.{w} C] :
    hr₃.extClass.comp hc₁.extClass rfl + hc₃.extClass.comp hr₁.extClass rfl =
      (0 : Ext D.X₃.X₃ D.X₁.X₁ 2) := by
  have hS := outer_shortExact hr₂ hc₃
  have hT := inner_shortExact hr₁ hr₂ hr₃ hc₁ hc₂ hc₃
  let eS : Ext D.X₃.X₃ (kernel (diagonal D)) 1 := hS.extClass
  let eT : Ext (D.X₃.X₁ ⊞ D.X₁.X₃) D.X₁.X₁ 1 := hT.extClass
  have h₁ : eS.comp (Ext.mk₀ (toRow hr₃)) (add_zero 1) = hr₃.extClass :=
    (ShortComplex.ShortExact.extClass_naturality hS hr₃
      { τ₁ := toRow hr₃, τ₂ := D.g.τ₂, τ₃ := 𝟙 _, comm₁₂ := toRow_f hr₃,
        comm₂₃ := (diagonal_eq D).symm.trans (Category.comp_id _).symm }).trans (Ext.mk₀_id_comp _)
  have h₂ : eS.comp (Ext.mk₀ (toColumn hc₃)) (add_zero 1) = hc₃.extClass :=
    (ShortComplex.ShortExact.extClass_naturality hS hc₃
      { τ₁ := toColumn hc₃, τ₂ := D.X₂.g, τ₃ := 𝟙 _, comm₁₂ := toColumn_f hc₃,
        comm₂₃ := (Category.comp_id _).symm }).trans (Ext.mk₀_id_comp _)
  have h₃ : (Ext.mk₀ biprod.inl).comp eT (zero_add 1) = hc₁.extClass :=
    (ShortComplex.ShortExact.extClass_naturality hc₁ hT
      { τ₁ := 𝟙 _, τ₂ := fromRow D, τ₃ := biprod.inl,
        comm₁₂ := (Category.id_comp (corner D)).trans corner_fromRow
        comm₂₃ := fromRow_lift hr₃ hc₃ }).symm.trans (Ext.comp_mk₀_id _)
  have h₄ : (Ext.mk₀ biprod.inr).comp eT (zero_add 1) = hr₁.extClass :=
    (ShortComplex.ShortExact.extClass_naturality hr₁ hT
      { τ₁ := 𝟙 _, τ₂ := fromColumn D, τ₃ := biprod.inr,
        comm₁₂ := (Category.id_comp (corner D)).trans corner_fromColumn
        comm₂₃ := fromColumn_lift hr₃ hc₃ }).symm.trans (Ext.comp_mk₀_id _)
  have h₅ : (Ext.mk₀ (biprod.lift (toRow hr₃) (toColumn hc₃))).comp eT (zero_add 1) = 0 :=
    hT.comp_extClass
  have h₆ : biprod.lift (toRow hr₃) (toColumn hc₃) =
      toRow hr₃ ≫ biprod.inl + toColumn hc₃ ≫ biprod.inr := biprod.lift_eq
  rw [h₆,Ext.mk₀_add,Ext.add_comp,← Ext.mk₀_comp_mk₀_assoc,← Ext.mk₀_comp_mk₀_assoc,h₃,h₄] at h₅
  have h₇ := congrArg (fun z ↦ eS.comp z rfl) h₅
  simp only [Ext.comp_add,Ext.comp_zero] at h₇
  rw [← h₁,← h₂,Ext.comp_assoc_of_second_deg_zero,Ext.comp_assoc_of_second_deg_zero]
  exact h₇

end ComplexGeometry.NineDiagram
