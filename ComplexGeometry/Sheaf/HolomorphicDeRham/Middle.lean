module

import ComplexGeometry.Sheaf.Cohomology.Connecting.LocalCriterion
public import ComplexGeometry.Sheaf.HolomorphicDeRham.Exterior
import ComplexGeometry.Surface.OneForm.DeRham.LocalPrimitive
public import ComplexGeometry.Sheaf.HolomorphicDeRham.Gradient
import ComplexGeometry.Surface.OneForm.DeRham.Gradient

/-!
# Exactness of the holomorphic de Rham sequence at the cotangent sheaf
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicDeRham

open CategoryTheory Opposite Module

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U V : Opens X} {x : X}
  [FiniteDimensional ℂ E] (e : Basis (Fin 2) ℂ E)

theorem exteriorSection_gradient (f : HolomorphicFunction E U) :
    exteriorSection e (gradient f) = 0 := by
  apply Subtype.ext
  funext y
  have he : representative (gradient f).val =ᶠ[𝓝 y.val]
      mvfderiv 𝓘(ℂ,E) (holomorphicGerms.extend f) := by
    filter_upwards [U.isOpen.eventually_mem y.property] with z hz
    rw [representative_apply _ hz]
    rfl
  exact (differential_congr e he).trans (differential_gradient e
    ((U.isOpen.eventually_mem y.property).mono fun _ hz ↦ holomorphicGerms.contMDiffAt_extend f hz))

theorem exists_gradient (s : sections E U) (hs : exteriorSection e s = 0) (hx : x ∈ U) :
    ∃ (V : Opens X) (i : V ≤ U), x ∈ V ∧
      ∃ f : HolomorphicFunction E V, gradient f = restrict i s := by
  have hc : ∀ᶠ y in 𝓝 x, RegularAt (representative s.val) y ∧
      differential e (representative s.val) y = 0 := by
    filter_upwards [U.isOpen.eventually_mem hx] with y hy
    exact ⟨regular s hy,congrArg (fun z : (canonicalLine E X).sectionsOn U ↦ z.val ⟨y,hy⟩) hs⟩
  obtain ⟨f,hf⟩ := exists_local_primitive e hc
  obtain ⟨W,hW,ho,hxW⟩ := mem_nhds_iff.mp (hf.and (U.isOpen.eventually_mem hx))
  let V : Opens X := ⟨W,ho⟩
  have i : V ≤ U := fun _ hy ↦ (hW hy).2
  let g : HolomorphicFunction E V := ⟨fun y ↦ f y.val,
    fun y ↦ (contMDiffAt_subtype_iff (x := y)).mpr (hW y.property).1.1⟩
  refine ⟨V,i,hxW,g,Subtype.ext ?_⟩
  funext y
  have h' : holomorphicGerms.extend g =ᶠ[𝓝 y.val] f := by
    filter_upwards [V.isOpen.eventually_mem y.property] with z hz
    exact holomorphicGerms.extend_apply g hz
  exact (gradient_congr (E := E) h').trans
    ((hW y.property).1.2.trans (representative_apply s.val (i y.property)))

variable (X)

theorem d₀_d₁ : d₀ E X ≫ d₁ X e = 0 := by
  ext U f
  exact exteriorSection_gradient e (f : HolomorphicFunction E (unop U : Opens X))

def middleComplex := ShortComplex.mk _ _ (d₀_d₁ X e)

theorem middle_exact : (middleComplex X e).Exact := by
  apply DirectImage.exact_of_local_preimages
  intro D s hs b hb
  exact exists_gradient e (s : sections E D) hs hb

end ComplexGeometry.HolomorphicDeRham
