module

import ComplexGeometry.Divisor.Reduced.ReducedDivision
public import ComplexGeometry.Divisor.Multiplicity.MaximalVanishing
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Divisor.Residual.ResidualHom
import ComplexGeometry.Divisor.Residual.VanishingCriterion
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A residual section cannot vanish on a whole component after maximal division
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U V : Opens M} {x : M}
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

open scoped moduleStalk

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ} {s : L.sections}
variable {a : K.sections} {b : K.Hom L}
variable {u : moduleCohomology A 0}
  {ν : Type*} {N : LineCocycle E M ν} {r : N.sections}
  {Z : Set M} (F : DivisorFrames s A) (hd : Dense {x | s.val x ≠ 0})

include F hd

theorem VanishesOn.tensor_of_eval_eq_zero (h : VanishesOn u a)
    (he : b.mapSections a = s) (hr : N.IsReducedSection r Z)
    (hb : ∀ x ∈ Z, b.val x = 0)
    (hv : ∀ x (hx : x ∈ Z), F.eval (zero_of_residual he (hb x hx)) (h.division x) = 0) :
    VanishesOn u (K.tensorSections N a r) := by
  apply vanishesOn_of_local_coeff F
  intro y
  obtain ⟨g,hg,⟨c,hc⟩,hg'⟩ := h.eval_division_coeff F he hd y
  refine ⟨c,ofFun hg,hc,?_⟩
  have hz : ∀ᶠ z in 𝓝 y, z ∈ Z → g z = 0 := by
    filter_upwards [hg',(K.domain _).isOpen.mem_nhds (K.mem_domain y)] with z hz hi hZ
    have hzero := (F.generator y z).eval_change (F.generator z z)
      (zero_of_residual he (hb z hZ)) (h.division z)
    unfold DivisorFrames.eval at hv
    rw [hv z hZ,mul_zero,hz (hb z hZ)] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (K.factor_ne_zero (K.mem_domain z) hi)
  obtain ⟨t,ht,heq⟩ := (hr (N.indexAt y) y (N.mem_domain y)).divides _ hg hz
  exact ⟨ofFun ht,(ofFun_eq_iff hg ((N.mem_sections_iff_at_index.mp r.property y).mul ht)).mpr heq⟩

theorem IsMaximalVanishing.exists_generator (h : IsMaximalVanishing s u a b)
    (hr : N.IsReducedSection r Z) (hne : Z.Nonempty) (hb : ∀ x ∈ Z, b.val x = 0) :
    ∃ x ∈ Z, IsDivisorGenerator s (h.vanishes.division x) := by
  by_contra! hn
  have he := h.vanishes.tensor_of_eval_eq_zero F hd h.factor hr hb (fun x hx ↦
    Classical.byContradiction fun hz ↦ hn x hx
      (((F.generator x x).eval_ne_zero_iff (zero_of_residual h.factor (hb x hx)) _).mp hz))
  obtain ⟨y,hy⟩ := hne
  exact h.nowhere_zero (hr.dividesSection_iff.mpr hb) he y ((hr.eq_zero_iff y).mpr hy)

variable {D Y : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace Y] [ChartedSpace D Y] {p : Y → M}

theorem IsMaximalVanishing.residualHom_ne_zero (h : IsMaximalVanishing s u a b)
    (hr : N.IsReducedSection r Z) (hne : Z.Nonempty)
    (hp : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ p) (hpZ : range p = Z)
    (hb : ∀ y, b.val (p y) = 0) :
    h.vanishes.residualHom F h.factor hd hp hb ≠ 0 := by
  subst Z
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := h.exists_generator F hd hr hne (by rintro _ ⟨y,rfl⟩; exact hb y)
  exact fun e ↦ ((h.vanishes.residualHom_ne_zero_iff F h.factor hd hp hb y).mpr hy)
    (congrFun (congrArg Subtype.val e) y)

end LineCocycle

end ComplexGeometry
