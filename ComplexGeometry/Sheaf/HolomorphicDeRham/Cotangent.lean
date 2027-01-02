module

public import ComplexGeometry.Sheaf.HolomorphicDeRham.Sections
public import ComplexGeometry.Sheaf.Canonical.PowerModule
import ComplexGeometry.Manifold.Germ.ScalarGerm

/-!
# The sheaf of holomorphic one-forms as a module over holomorphic functions
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicDeRham

open CategoryTheory Opposite Module

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U V : Opens X} {x : X}

/-- Restrict a holomorphic covector section to a smaller open set. -/
@[expose] def restrict (h : U ≤ V) : sections E V →ₗ[ℂ] sections E U where
  toFun s := ⟨fun y ↦ s.val ⟨y.val,h y.property⟩,fun _ hy ↦
    (regular s (h hy)).congr (representative_restrict s.val h hy).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance sectionSMul : SMul (HolomorphicFunction E U) (sections E U) where
  smul g s := ⟨fun y ↦ g y • s.val y,by
    intro x hx
    have hs := regular s hx
    unfold RegularAt at hs
    have he : RegularAt (holomorphicGerms.extend g • representative s.val) x :=
      (holomorphicGerms.contMDiffAt_extend g hx).smul hs
    apply he.congr
    filter_upwards [U.isOpen.eventually_mem hx] with y hy
    change holomorphicGerms.extend g y • representative s.val y = _
    rw [holomorphicGerms.extend_apply _ hy,representative_apply _ hy,
      representative_apply _ hy]⟩

instance sectionModule : Module (HolomorphicFunction E U) (sections E U) := by
  refine Module.ofMinimalAxioms (R := HolomorphicFunction E U) (M := sections E U) ?_ ?_ ?_ ?_
  · exact fun g s t ↦ Subtype.ext (funext fun y ↦ smul_add (g y) (s.val y) (t.val y))
  · exact fun g h s ↦ Subtype.ext (funext fun y ↦ add_smul (g y) (h y) (s.val y))
  · exact fun g h s ↦ Subtype.ext (funext fun y ↦ mul_smul (g y) (h y) (s.val y))
  · exact fun s ↦ Subtype.ext (funext fun y ↦ one_smul ℂ (s.val y))

variable (E X)

@[expose] def predicate : TopCat.LocalPredicate (fun _ : TopCat.of X ↦ E →L[ℂ] ℂ) where
  pred {U} s := s ∈ sections E U
  res {U V} i s hs := (restrict i.le (⟨s,hs⟩ : sections E V)).property
  locality := by
    intro U f h x hx
    obtain ⟨V,hv,i,hi⟩ := h ⟨x,hx⟩
    exact (regular (⟨_,hi⟩ : sections E V) hv).congr (representative_restrict f i.le hv)

@[expose] def presheaf : TopCat.Presheaf (ModuleCat.{0} ℂ) (TopCat.of X) where
  obj U := ModuleCat.of ℂ (sections E (unop U))
  map i := ModuleCat.ofHom (restrict i.unop.le)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

theorem isSheaf_presheaf : (presheaf E X).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget _) _).mpr
  exact TopCat.subpresheafToTypes.isSheaf (predicate E X)

/-- Holomorphic one-forms in the same preferred tangent frames as the
global space of holomorphic one-forms. -/
@[expose] def cotangent : SheafOfModules.{0} (holomorphicStructureSheaf E X) :=
  modulesOfVectorSheaf _ ⟨presheaf E X,isSheaf_presheaf E X⟩
    (act := fun V ↦ sectionModule (E := E) (U := unop V))
    (fun ⦃_ _⦄ _ _ _ ↦ rfl)

end ComplexGeometry.HolomorphicDeRham
