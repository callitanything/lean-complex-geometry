module

import ComplexGeometry.LineBundle.Section.Tangent.Division
public import ComplexGeometry.LineBundle.Section.Operations
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.VectorField.ChartVelocity
import ComplexGeometry.LineBundle.Section.Tangent.Extension

/-!
# Dividing a map from a line bundle to the tangent bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (R : LineCocycle E X ι) (A : LineCocycle E X κ)
  (s : A.sections) (F : ι → X → E)
  (hg : ∀ i j y, y ∈ R.domain i → y ∈ R.domain j → F j y = (R.factor i j y)⁻¹ • F i y)
  [FiniteDimensional ℂ E] {D : Set X}

include hg in
/-- Divide a map to the tangent bundle by a section of another line.
Local divisibility is checked in the preferred frames on a dense set.
The multiplication identity then holds on all of the manifold. -/
theorem exists_tangent_map_quotient (hD : Dense D) (hn : ∀ y ∈ D, s.val y ≠ 0)
    (hf : ∀ i y, y ∈ R.domain i → IsHolomorphicVectorFieldAt (F i) y)
    (P : X → E → Prop)
    (h : ∀ x, ∃ W : X → E, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x ∧ P x (W x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ D →
        A.coeff s.val (A.indexAt x) y • W y = chartVelocity (F (R.indexAt x)) x y) :
    let L := R.tensor A
    ∃ V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y, (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      (∀ x, P x (V x)) ∧ (∀ x, s.val x • V x = F (R.indexAt x) x) := by
  let Q (x : X) (w : E) := P x w ∧ s.val x • w = F (R.indexAt x) x
  let Z (y : X) := (s.val y)⁻¹ • F (R.indexAt y) y
  have hh (x : X) : ∃ W : X → E, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x ∧ Q x (W x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ D → W y =
        (R.tensor A).factor ((R.tensor A).indexAt x) ((R.tensor A).indexAt y) y •
          chartVelocity Z x y := by
    obtain ⟨W,hw,hp,he⟩ := h x
    refine ⟨W,hw,⟨hp,R.tangent_product_of_dense A s F hD hw (hf _ _ (R.mem_domain x)) he⟩,?_⟩
    filter_upwards [he,(R.domain _).isOpen.eventually_mem (R.mem_domain x),
      (A.domain _).isOpen.eventually_mem (A.mem_domain x)] with y hy hr ha
    intro hd
    exact R.tangent_quotient_change A s F hg hr ha (hn y hd) (hy hd)
  obtain ⟨V,hV,hQ,_⟩ := (R.tensor A).exists_tangent_map_of_chart_extensions hD Z Q hh
  exact ⟨V,hV,fun x ↦ (hQ x).1,fun x ↦ (hQ x).2⟩

end ComplexGeometry.LineCocycle
