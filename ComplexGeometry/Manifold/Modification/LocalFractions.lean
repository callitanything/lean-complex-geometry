module

import ComplexGeometry.Manifold.Modification.DirectSupport
import ComplexGeometry.Manifold.Modification.ScalarTube
import ComplexGeometry.LineBundle.Section.Identity
public import ComplexGeometry.LineBundle.Basic
public import ComplexGeometry.Manifold.Germ.HolomorphicGerms
public import ComplexGeometry.Manifold.Modification.FiniteCenterModification
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Manifold.Germ.GermPersistence

/-!
# Local fractions on the base of a modification
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsModificationOffFinite

open Module LineCocycle holomorphicGerms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X Y : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {p : X → Y} (hp : IsModificationOffFinite E p) {ι : Type*} (L : LineCocycle E X ι)

variable {L}

include hp in
theorem exists_local_fraction (d : 2 ≤ finrank ℂ E)
    (s t : L.sections) (ht : Dense {x | t.val x ≠ 0}) (y : Y) :
    ∃ (a b : Y → ℂ) (_ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a y)
      (hb : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ b y), ofFun hb ≠ 0 ∧
      ∀ᶠ z in 𝓝 y, ∀ x, p x = z → a z * t.val x = b z * s.val x := by
  let K := L.homLine (trivial E X)
  obtain ⟨U,hy,v,hv⟩ := hp.exists_nonzero_tube_section K y
  obtain ⟨a,ha,ea⟩ := hp.exists_descended_pairing L d v s
  obtain ⟨b,hb,eb⟩ := hp.exists_descended_pairing L d v t
  have hu := U.isOpen.mem_nhds hy
  refine ⟨a,b,(ha y hy).contMDiffAt hu,(hb y hy).contMDiffAt hu,?_,?_⟩
  · apply (ofFun_eq_zero_iff _).not.mpr
    intro hz
    obtain ⟨V,hV,ho,hyV⟩ := mem_nhds_iff.mp (inter_mem hu hz)
    let W : Opens Y := ⟨V,ho⟩
    let T := fiberTube hp.holomorphic.continuous W
    apply hv W (fun _ h ↦ (hV h).1) hyV
    have hD : Dense ((Subtype.val : T → X) ⁻¹' {x | t.val x ≠ 0}) :=
      ht.preimage T.isOpen.isOpenEmbedding_subtypeVal.isOpenMap
    apply eq_of_dense (L := K.restrict T) hD
    intro x hx
    have hxV : p x.val ∈ V := x.property
    have he := eb ⟨x.val,(hV hxV).1⟩
    exact (mul_eq_zero.mp (he.symm.trans (hV hxV).2)).resolve_right hx
  · filter_upwards [hu] with z hz
    rintro x rfl
    rw [ea ⟨x,hz⟩,eb ⟨x,hz⟩]
    ring

end ComplexGeometry.IsModificationOffFinite
