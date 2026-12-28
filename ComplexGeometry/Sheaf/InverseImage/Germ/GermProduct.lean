module

public import ComplexGeometry.Manifold.Germ.ScalarGerm
public import ComplexGeometry.Sheaf.Module.Local.ModuleStalk

/-!
# Multiplying a module germ by a scalar germ
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U V : Opens M} {x : M}
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  {u u' : holomorphicGerms E x} {v w w' : moduleStalk A x}

namespace moduleStalk

/-- Use the structure sheaf action on sections through its concrete scalar ring. -/
scoped instance sectionModule :
    Module (HolomorphicFunction E U) (A.val.obj (op U)) :=
  inferInstanceAs (Module (Coeff (holomorphicStructureSheaf E M) U) (Sec A U))

end moduleStalk

open scoped moduleStalk

theorem restrict_section_smul (i : V ≤ U) (f : HolomorphicFunction E U)
    (a : A.val.obj (op U)) :
    rst A i (f • a) = holomorphicRestrict i f • rst A i a :=
  rst_smul A i f a

/-- The product of two germs computed on a common neighbourhood. -/
def GermProduct (u : holomorphicGerms E x) (v w : moduleStalk A x) : Prop :=
  ∃ (U : Opens M) (hx : x ∈ U) (f : HolomorphicFunction E U) (a : A.val.obj (op U)),
    ofOpen E hx f = u ∧ moduleGerm A hx a = v ∧ moduleGerm A hx (f • a) = w

theorem GermProduct.unique (p : GermProduct u v w) (q : GermProduct u v w') : w = w' := by
  obtain ⟨U,hx,f,a,rfl,rfl,rfl⟩ := p
  obtain ⟨V,hy,g,b,hg,hb,rfl⟩ := q
  obtain ⟨W,hw,i,j,he⟩ := ofOpen_eq hg.symm
  obtain ⟨D,hd,k,l,he'⟩ := moduleGerm_eq hb.symm
  have h : x ∈ W ⊓ D := ⟨hw,hd⟩
  have h₁ : W ⊓ D ≤ W := inf_le_left
  have h₂ : W ⊓ D ≤ D := inf_le_right
  rw [← moduleGerm_res (h₁.trans i) h (f • a),← moduleGerm_res (h₁.trans j) h (g • b),
    restrict_section_smul,restrict_section_smul]
  have hf : holomorphicRestrict (h₁.trans i) f = holomorphicRestrict (h₁.trans j) g :=
    congrArg (holomorphicRestrict h₁) he
  have ha : rst A (h₂.trans k) a = rst A (h₂.trans l) b := by
    rw [← rst_rst A h₂ k,← rst_rst A h₂ l,he']
  rw [hf,ha]

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem exists_scalar_moduleGerm (u : holomorphicGerms E x) (v : moduleStalk A x) :
    ∃ (V : Opens M) (hy : x ∈ V) (f : HolomorphicFunction E V) (a : A.val.obj (op V)),
      ofOpen E hy f = u ∧ moduleGerm A hy a = v := by
  obtain ⟨W,_,hw,g,rfl⟩ := exists_ofOpen u (show x ∈ (⊤ : Opens M) from trivial)
  obtain ⟨V,i,hv,a,rfl⟩ := exists_moduleGerm v hw
  exact ⟨V,hv,holomorphicRestrict i g,a,ofOpen_restrict i hv g,rfl⟩

theorem exists_germProduct (u : holomorphicGerms E x) (v : moduleStalk A x) :
    ∃ w, GermProduct u v w := by
  obtain ⟨W,hw,g,a,rfl,rfl⟩ := exists_scalar_moduleGerm u v
  exact ⟨_,W,hw,g,a,rfl,rfl,rfl⟩

instance moduleStalkSMul : SMul (holomorphicGerms E x) (moduleStalk A x) where
  smul u v := (exists_germProduct u v).choose

theorem ofOpen_smul_moduleGerm (hx : x ∈ U) (f : HolomorphicFunction E U)
    (a : A.val.obj (op U)) :
    ofOpen E hx f • moduleGerm A hx a = moduleGerm A hx (f • a) :=
  (exists_germProduct (ofOpen E hx f) (moduleGerm A hx a)).choose_spec.unique
    ⟨U,hx,f,a,rfl,rfl,rfl⟩

end ComplexGeometry
