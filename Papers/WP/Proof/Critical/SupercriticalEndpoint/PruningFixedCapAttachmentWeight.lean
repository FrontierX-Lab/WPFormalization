import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierObjects

/-! The original physical weights in the fixed-positive cap part of
Appendix Q.7. Each test reads the rooted area and physical waist length. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ENNReal Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Spectral
universe u v w
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}

def nativeFixedCapAttachmentLengthWeight (k l : ℕ) (t : ℝ) : ℝ :=
  (2 * ((l : ℝ) - 1) / ((k : ℝ) - 1)) ^ 2 * (Real.pi / t)

/-- All lengths and areas belong to the original cap's actual model.
The inherited cuff chooses the component discarded by the away test. -/
def nativeFixedCapAreaAttachmentSlice (M : HuangBorderedModuliFamily.{u,v,w} G)
    (k : ℕ) (hs : Stable 0 (k+1)) (L : ℝ) (hL : 0 < L) (d : ℝ) (l : ℕ)
    (X : G.Moduli 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L))) : ℝ≥0∞ :=
  let Y := M.realize 0 k 1 hs (fun _ => L) (fun _ => hL) X
  let root := curveParam Y.model (Y.boundary.curve (Y.boundaryIndex 0)) 0
  ∑ γ ∈ Y.model.curves.short d,
    if SimpleTrace Y.model γ ∧ Y.model.curves.trace γ ⊆ intrinsicInterior Y.model ∧
      (Y.model.surface.area ((Y.model.curves.trace γ)ᶜ \
        connectedComponentIn (Y.model.curves.trace γ)ᶜ root)).toReal =
          2 * Real.pi * ((l : ℝ) - 1)
    then ENNReal.ofReal (nativeFixedCapAttachmentLengthWeight k l (Y.model.curves.length γ))
    else 0

/-- Sum over the feasible allocations of the two shores' cusp counts.
The squared mass ratio is the upper weight used for trimming in Q.7. -/
def nativeFixedCapAttachmentMajorant (M : HuangBorderedModuliFamily.{u,v,w} G)
    (k : ℕ) (hs : Stable 0 (k+1)) (L : ℝ) (hL : 0 < L) (d : ℝ)
    (X : G.Moduli 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L))) : ℝ≥0∞ :=
  ∑ a ∈ Finset.Icc 1 (k-2), nativeFixedCapAreaAttachmentSlice M k hs L hL d (k-a) X

end WP.V5.Stage1.PruningAttachment
