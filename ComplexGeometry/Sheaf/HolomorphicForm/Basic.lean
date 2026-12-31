module

public import ComplexGeometry.Manifold.Germ.ScalarGerm
public import ComplexGeometry.Sheaf.Canonical.PowerModule
public import ComplexGeometry.Sheaf.HolomorphicForm.Regular

/-!
# The sheaf of holomorphic forms of a given degree

Sections over an open set are holomorphic fields of alternating forms on
the tangent spaces. Holomorphic functions act by pointwise multiplication.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology Classical

namespace ComplexGeometry.HolomorphicForm

open CategoryTheory Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {p : ℕ} {U V : Opens X} {x : X}

/-- Extend by zero to state regularity. Only the values on the open set matter. -/
def representative (s : U → E [⋀^Fin p]→L[ℂ] ℂ) (x : X) : E [⋀^Fin p]→L[ℂ] ℂ :=
  if h : x ∈ U then s ⟨x,h⟩ else 0

omit [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem representative_apply (s : U → E [⋀^Fin p]→L[ℂ] ℂ) (hx : x ∈ U) :
    representative s x = s ⟨x,hx⟩ := dite_eq_left hx

omit [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem representative_eventuallyEq {s : U → E [⋀^Fin p]→L[ℂ] ℂ}
    {α : X → E [⋀^Fin p]→L[ℂ] ℂ} (h : ∀ y : U, s y = α y) (hx : x ∈ U) :
    representative s =ᶠ[𝓝 x] α := by
  filter_upwards [U.isOpen.eventually_mem hx] with y hy
  rw [representative_apply _ hy,h]

variable (E p U) in
/-- Holomorphic forms of degree `p` over an open set. -/
def sections : Submodule ℂ (U → E [⋀^Fin p]→L[ℂ] ℂ) where
  carrier := {s | ∀ x ∈ U, RegularAt (representative s) x}
  zero_mem' := fun _ hx ↦ regularAt_zero.congr (representative_eventuallyEq (fun _ ↦ rfl) hx).symm
  add_mem' := by
    intro s t hs ht x hx
    apply ((hs x hx).add (ht x hx)).congr
    refine (representative_eventuallyEq (fun y ↦ ?_) hx).symm
    rw [Pi.add_apply,Pi.add_apply,representative_apply _ y.property,representative_apply _ y.property]
  smul_mem' := by
    intro c s hs x hx
    apply ((hs x hx).smul (contMDiffAt_const (c := c))).congr
    refine (representative_eventuallyEq (fun y ↦ ?_) hx).symm
    rw [Pi.smul_apply,representative_apply _ y.property]

theorem regular (s : sections E p U) (hx : x ∈ U) : RegularAt (representative s.val) x :=
  s.property x hx

@[ext] theorem sections_ext {s t : sections E p U} (h : ∀ y, s.val y = t.val y) : s = t :=
  Subtype.ext (funext h)

/-- Restriction keeps the value at each point. -/
def restrict (h : U ≤ V) : sections E p V →ₗ[ℂ] sections E p U where
  toFun s := ⟨fun y ↦ s.val ⟨y.val,h y.property⟩,fun _ hx ↦
    (regular s (h hx)).congr (representative_eventuallyEq
      (fun y ↦ (representative_apply _ (h y.property)).symm) hx).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_apply (h : U ≤ V) (s : sections E p V) (y : U) :
    (restrict h s).val y = s.val ⟨y.val,h y.property⟩ := rfl

instance sectionSMul : SMul (HolomorphicFunction E U) (sections E p U) where
  smul g s := ⟨fun y ↦ g y • s.val y,fun x hx ↦ by
    apply ((regular s hx).smul (holomorphicGerms.contMDiffAt_extend g hx)).congr
    refine (representative_eventuallyEq (fun y ↦ ?_) hx).symm
    rw [holomorphicGerms.extend_apply _ y.property,representative_apply _ y.property]⟩

theorem smul_apply (g : HolomorphicFunction E U) (s : sections E p U) (y : U) :
    (g • s).val y = g y • s.val y := rfl

instance sectionModule : Module (HolomorphicFunction E U) (sections E p U) := by
  refine Module.ofMinimalAxioms (R := HolomorphicFunction E U) (M := sections E p U) ?_ ?_ ?_ ?_
  · exact fun g s t ↦ Subtype.ext (funext fun y ↦ smul_add (g y) (s.val y) (t.val y))
  · exact fun g h s ↦ Subtype.ext (funext fun y ↦ add_smul (g y) (h y) (s.val y))
  · exact fun g h s ↦ Subtype.ext (funext fun y ↦ mul_smul (g y) (h y) (s.val y))
  · exact fun s ↦ Subtype.ext (funext fun y ↦ one_smul ℂ (s.val y))

variable (E X p)

def predicate : TopCat.LocalPredicate (fun _ : TopCat.of X ↦ E [⋀^Fin p]→L[ℂ] ℂ) where
  pred {U} s := s ∈ sections E p U
  res {U V} i s hs := (restrict i.le (⟨s,hs⟩ : sections E p V)).property
  locality := by
    intro U f h x hx
    obtain ⟨V,hv,i,hi⟩ := h ⟨x,hx⟩
    exact (regular (⟨_,hi⟩ : sections E p V) hv).congr (representative_eventuallyEq
      (fun y ↦ (representative_apply f (i.le y.property)).symm) hv)

def presheaf : TopCat.Presheaf (ModuleCat.{0} ℂ) (TopCat.of X) where
  obj U := ModuleCat.of ℂ (sections E p (unop U))
  map i := ModuleCat.ofHom (restrict i.unop.le)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

theorem isSheaf_presheaf : (presheaf E X p).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget _) _).mpr
  exact TopCat.subpresheafToTypes.isSheaf (predicate E X p)

/-- Holomorphic forms of degree `p` as a module over holomorphic functions. -/
def moduleSheaf : SheafOfModules.{0} (holomorphicStructureSheaf E X) :=
  modulesOfVectorSheaf _ ⟨presheaf E X p,isSheaf_presheaf E X p⟩
    (act := fun V ↦ sectionModule (E := E) (p := p) (U := unop V))
    (fun ⦃_ _⦄ _ _ _ ↦ rfl)

end ComplexGeometry.HolomorphicForm
