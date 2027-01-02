module

public import ComplexGeometry.LineBundle.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import CompactSections

/-!
# The holomorphic bundle of a line cocycle

A cocycle gives a smooth vector bundle over the complex field. Its sections
in the atlas description agree with sections of the glued bundle.
-/

@[expose] public noncomputable section

open Bundle Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (L : LineCocycle E M ι)

/-- Glue copies of the complex line using the specified changes of coefficients. -/
def bundleCore : VectorBundleCore ℂ M ℂ ι where
  baseSet i := L.domain i
  isOpen_baseSet i := (L.domain i).isOpen
  indexAt := L.indexAt
  mem_baseSet_at := L.mem_domain
  coordChange i j x := L.factor i j x • ContinuousLinearMap.id ℂ ℂ
  coordChange_self := by
    intro i x hx v
    simp [L.self i x hx]
  continuousOn_coordChange := by
    intro i j
    exact (L.regular i j).continuousOn.smul continuousOn_const
  coordChange_comp := by
    intro i j k x hx v
    change L.factor j k x * (L.factor i j x * v) = L.factor i k x * v
    rw [L.comp i j k x hx.1.1 hx.1.2 hx.2, mul_assoc]

instance bundleCoreIsContMDiff : L.bundleCore.IsContMDiff 𝓘(ℂ, E) ∞ where
  contMDiffOn_coordChange := by
    intro i j
    exact (L.regular i j).smul (contMDiffOn_const (c := ContinuousLinearMap.id ℂ ℂ))

/-- The stored value at a point is the fiber coordinate in its preferred frame. -/
def sectionsEquiv :
    L.sections ≃ₗ[ℂ] ContMDiffSection 𝓘(ℂ, E) ℂ ∞ L.bundleCore.Fiber where
  toFun s := ⟨fun x ↦ s.val x, by
    intro p
    apply (contMDiffAt_section_iff (E := L.bundleCore.Fiber) p).mpr
    exact (L.mem_sections_iff_at_index.mp s.property) p
  ⟩
  invFun t := ⟨fun x ↦ t x, by
    intro i
    let e := L.bundleCore.localTriv i
    have : MemTrivializationAtlas e := ⟨i, rfl⟩
    have hmap : MapsTo (fun x ↦ TotalSpace.mk' ℂ x (t x)) (L.domain i) e.source :=
      fun x hx ↦ hx
    exact ((e.contMDiffOn_iff hmap).mp t.contMDiff.contMDiffOn).2
  ⟩
  left_inv := by
    intro s
    rfl
  right_inv := by
    intro t
    rfl
  map_add' := by
    intro s t
    rfl
  map_smul' := by
    intro c s
    rfl

theorem finiteDimensional_sections [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M] : FiniteDimensional ℂ L.sections := by
  have := CompactSections.finiteDimensional_holomorphic_sections (E := E) (F := ℂ)
    L.bundleCore.Fiber
  exact L.sectionsEquiv.symm.finiteDimensional

end ComplexGeometry.LineCocycle
