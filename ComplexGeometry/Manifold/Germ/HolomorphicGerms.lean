module

public import Mathlib.Topology.Germ
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Algebra.Structures
public import ComplexGeometry.Sheaf.Function.Structure

/-!
# The local ring of holomorphic function germs on a complex manifold
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {f g : M → ℂ}

variable (E x) in
/-- Holomorphic germs as a subring of germs for the neighborhood filter. -/
def holomorphicGerms : Subring (Germ (𝓝 x) ℂ) where
  carrier := {u | ∃ f : M → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x ∧ (f : Germ (𝓝 x) ℂ) = u}
  one_mem' := ⟨1,contMDiffAt_const,rfl⟩
  zero_mem' := ⟨0,contMDiffAt_const,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,hf.add hg,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f*g,hf.mul hg,rfl⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨-f,hf.neg,rfl⟩

namespace holomorphicGerms

/-- Take the germ of a function holomorphic at the point. -/
def ofFun (h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) : holomorphicGerms E x :=
  ⟨f,f,h,rfl⟩

theorem exists_rep (u : holomorphicGerms E x) :
    ∃ (f : M → ℂ) (h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x), ofFun h = u := by
  obtain ⟨f,hf,he⟩ := u.property
  exact ⟨f,hf,Subtype.ext he⟩

theorem ofFun_eq_iff (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x) :
    ofFun hf = ofFun hg ↔ f =ᶠ[𝓝 x] g :=
  Subtype.ext_iff.trans Germ.coe_eq

variable (E x) in
def constants : ℂ →+* holomorphicGerms E x where
  toFun c := ofFun (f := fun _ ↦ c) contMDiffAt_const
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl

instance instAlgebra : Algebra ℂ (holomorphicGerms E x) := (constants E x).toAlgebra

/-- Evaluation of a germ at its center. -/
def value : holomorphicGerms E x →ₐ[ℂ] ℂ where
  __ := Germ.valueRingHom.comp (holomorphicGerms E x).subtype
  commutes' _ := rfl

@[simp] theorem value_ofFun (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) :
    value (ofFun hf) = f x := rfl

theorem isUnit_iff (u : holomorphicGerms E x) : IsUnit u ↔ value u ≠ 0 := by
  refine ⟨fun h ↦ (h.map value).ne_zero, ?_⟩
  obtain ⟨f,hf,rfl⟩ := exists_rep u
  rw [value_ofFun]
  intro he
  have hi : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ (f y)⁻¹) x := hf.inv₀ he
  refine IsUnit.of_mul_eq_one (ofFun hi) ?_
  apply Subtype.ext
  change (↑(fun y ↦ f y * (f y)⁻¹) : Germ (𝓝 x) ℂ) = ((fun _ : M ↦ (1 : ℂ)) : Germ (𝓝 x) ℂ)
  exact Germ.coe_eq.mpr ((hf.continuousAt.eventually_ne he).mono fun _ hy ↦ mul_inv_cancel₀ hy)

instance instIsLocalRing : IsLocalRing (holomorphicGerms E x) :=
  IsLocalRing.of_nonunits_add fun a b ha hb ↦ by
    simp only [mem_nonunits_iff,isUnit_iff,not_not] at ha hb ⊢
    rw [map_add,ha,hb,zero_add]

end holomorphicGerms

end ComplexGeometry
