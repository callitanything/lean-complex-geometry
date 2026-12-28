module

public import ComplexGeometry.LineBundle.Tensor.Bundle

/-!
# The tensor comparison is continuous on total spaces
-/

public section

open Bundle FiberBundle TauCeti Filter Module Topology
open scoped Manifold ContDiff TensorProduct

namespace ComplexGeometry.LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] (L : LineCocycle E M ι)
  (K : LineCocycle E M κ)

variable [∀ x : M, TopologicalSpace (L.bundleCore.Fiber x ⊗[ℂ] K.bundleCore.Fiber x)]
  [∀ x : M, IsModuleTopology ℂ (L.bundleCore.Fiber x ⊗[ℂ] K.bundleCore.Fiber x)]

local notation "V" => L.bundleCore.Fiber
local notation "W" => K.bundleCore.Fiber
local notation "U" => VectorBundleCore.Fiber (bundleCore (tensor L K))
local notation "P" => ProjectiveTensor ℂ ℂ ℂ
local notation "T" => fun x : M ↦ V x ⊗[ℂ] W x

theorem tensorBundleEquiv_trivialization (b x : M) (h : x ∈ (trivializationAt ℂ U b).baseSet)
    (a : ℂ) :
    (trivializationAt P T b (TotalSpace.mk' P x (L.tensorBundleEquiv K x a))).2 =
      modelTensorEquiv (trivializationAt ℂ U b (TotalSpace.mk' ℂ (E := U) x a)).2 := by
  have h' : x ∈ (trivializationAt ℂ V b).baseSet ∩ (trivializationAt ℂ W b).baseSet := h
  rw [tensorProduct_trivializationAt]
  erw [L.tensorBundleEquiv_apply K]
  have ht := Bundle.Trivialization.tensorProduct_apply_mk_tmul (𝕜 := ℂ) h' (1 : ℂ) a
  refine (congrArg Prod.snd ht).trans ?_
  change (⟨(L.factor (L.indexAt x) (L.indexAt b) x * 1) ⊗ₜ[ℂ]
    (K.factor (K.indexAt x) (K.indexAt b) x * (a : ℂ))⟩ : P) =
    modelTensorEquiv ((L.factor (L.indexAt x) (L.indexAt b) x *
      K.factor (K.indexAt x) (K.indexAt b) x) * (a : ℂ))
  rw [mul_one, mul_assoc, modelTensorEquiv_mul]

theorem continuous_tensorBundleEquiv :
    Continuous fun v : TotalSpace ℂ U ↦ TotalSpace.mk' P (E := T)
      v.proj (L.tensorBundleEquiv K v.proj v.snd) := by
  refine continuous_iff_continuousAt.mpr fun v ↦ (continuousAt_totalSpace P _).mpr ?_
  have h := (continuousAt_totalSpace ℂ (id : TotalSpace ℂ U → _)
    (x₀ := v)).mp continuousAt_id
  refine ⟨h.1,(modelTensorEquiv.continuous.continuousAt.comp h.2).congr ?_⟩
  filter_upwards [h.1.eventually
    ((trivializationAt ℂ U v.proj).open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ U _))]
      with w hw
  exact (L.tensorBundleEquiv_trivialization K v.proj w.proj hw w.snd).symm

end ComplexGeometry.LineCocycle
