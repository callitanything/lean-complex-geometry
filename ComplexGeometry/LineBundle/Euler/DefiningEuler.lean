module

public import ComplexGeometry.LineBundle.Euler.SupportedEuler
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.LineBundle.Euler.LineEulerClass

/-!
# The Euler class supported on a smooth hypersurface

Over the domain of a frame this class is the pullback of the local
generator at the origin by the equation in that frame.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti Bundle Set
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle.IsDefiningSection

open Singular

variable {E ι : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
  {S : Set X} {L : LineCocycle E X ι} {s : L.sections} (hs : IsDefiningSection s S)

attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars

def relativeEuler : Supported S integerCoefficients.{0} 2 :=
  supportedEuler (V := L.bundleCore.Fiber) (s := L.sectionsEquiv s)
    (L.sectionsEquiv s).contMDiff.continuous (fun x hx h ↦ hx ((hs.zero_iff x).mp h))

theorem forget_relativeEuler :
    Supported.forget hs.relativeEuler = L.eulerClass :=
  forget_supportedEuler (V := L.bundleCore.Fiber) (s := L.sectionsEquiv s)
    (L.sectionsEquiv s).contMDiff.continuous (fun x hx h ↦ hx ((hs.zero_iff x).mp h))

theorem pullback_relativeEuler {T : Set Y} (g : C(Y, X)) (hg : MapsTo g Tᶜ Sᶜ)
    {j : ι} (hj : ∀ y, g y ∈ L.domain j) (σ : C(Y, ℂ))
    (hσ : ∀ y, σ y = L.coeff s.val j (g y)) (hn : MapsTo σ Tᶜ {0}ᶜ) :
    Supported.pullback g hg hs.relativeEuler =
      Supported.pullback σ hn (Complex.orientation.localCohomologyClass
        Complex.finrank_real_complex) :=
  pullback_supportedEuler (V := L.bundleCore.Fiber) (s := L.sectionsEquiv s)
    (L.sectionsEquiv s).contMDiff.continuous (fun x hx h ↦ hx ((hs.zero_iff x).mp h))
    g hg (L.bundleCore.localTriv j) hj σ hσ hn

end ComplexGeometry.LineCocycle.IsDefiningSection
