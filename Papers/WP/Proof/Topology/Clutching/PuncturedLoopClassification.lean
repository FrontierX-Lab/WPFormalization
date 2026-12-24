import Papers.WP.Proof.Topology.Clutching.ComplexRadialHomotopy
import Papers.WP.Proof.Topology.Clutching.CircleFundamentalGroup

noncomputable section
namespace WP.ComplexPhaseHomotopy
open WP.CircleLift Set Topology
open scoped unitInterval

def phaseLoop (γ : Path nonzeroOne nonzeroOne) : Path (1 : Circle) 1 :=
  (γ.map radialProjection.continuous).cast radialProjection_one.symm radialProjection_one.symm

def includeLoop (γ : Path (1 : Circle) 1) : Path nonzeroOne nonzeroOne :=
  γ.map circleInclusion.continuous

theorem phaseLoop_apply (γ : Path nonzeroOne nonzeroOne) (t : I) :
    phaseLoop γ t = radialProjection (γ t) := rfl

theorem includeLoop_apply (γ : Path (1 : Circle) 1) (t : I) :
    includeLoop γ t = circleInclusion (γ t) := rfl

theorem phaseLoop_includeLoop (γ : Path (1 : Circle) 1) : phaseLoop (includeLoop γ) = γ := by
  apply Path.ext
  funext t
  exact radialProjection_inclusion (γ t)

theorem phaseLoop_trans (γ δ : Path nonzeroOne nonzeroOne) :
    phaseLoop (γ.trans δ) = (phaseLoop γ).trans (phaseLoop δ) := by
  apply Path.ext
  funext t
  simp only [phaseLoop_apply,Path.trans_apply]
  split_ifs <;> rfl

def radialLoopHomotopy (γ : Path nonzeroOne nonzeroOne) :
    γ.Homotopy (includeLoop (phaseLoop γ)) where
  toFun p := radialDeformation p.1 (γ p.2)
  continuous_toFun := radialDeformation_continuous.comp
    (continuous_fst.prodMk (γ.continuous.comp continuous_snd))
  map_zero_left t := radialDeformation_zero (γ t)
  map_one_left t := radialDeformation_one (γ t)
  prop' s t ht := by
    rcases ht with ht | ht
    · subst t
      change radialDeformation s (γ 0) = γ 0
      rw [γ.source]
      exact radialDeformation_circle s 1
    · have ht' : t=1 := ht
      subst t
      change radialDeformation s (γ 1) = γ 1
      rw [γ.target]
      exact radialDeformation_circle s 1

theorem phaseLoop_homotopic {γ δ : Path nonzeroOne nonzeroOne} (h : γ.Homotopic δ) :
    (phaseLoop γ).Homotopic (phaseLoop δ) :=
  (h.map radialProjection).pathCast radialProjection_one.symm radialProjection_one.symm

theorem includeLoop_homotopic {γ δ : Path (1 : Circle) 1} (h : γ.Homotopic δ) :
    (includeLoop γ).Homotopic (includeLoop δ) := h.map circleInclusion

/-- Winding of a genuine punctured-plane loop, through its actual unit phase. -/
def puncturedWinding (γ : Path nonzeroOne nonzeroOne) : ℤ := winding (phaseLoop γ)

theorem puncturedWinding_include (γ : Path (1 : Circle) 1) :
    puncturedWinding (includeLoop γ) = winding γ := by
  rw [puncturedWinding,phaseLoop_includeLoop]

theorem puncturedWinding_trans (γ δ : Path nonzeroOne nonzeroOne) :
    puncturedWinding (γ.trans δ) = puncturedWinding γ + puncturedWinding δ := by
  rw [puncturedWinding,phaseLoop_trans,winding_trans]
  rfl

theorem puncturedWinding_eq_iff_homotopic (γ δ : Path nonzeroOne nonzeroOne) :
    puncturedWinding γ = puncturedWinding δ ↔ γ.Homotopic δ := by
  constructor
  · intro h
    have hp := includeLoop_homotopic ((winding_eq_iff_homotopic _ _).mp h)
    exact Path.Homotopic.trans ⟨radialLoopHomotopy γ⟩
      (hp.trans (Path.Homotopic.symm ⟨radialLoopHomotopy δ⟩))
  · intro h
    exact winding_homotopic (phaseLoop_homotopic h)

def puncturedWindingClass : Path.Homotopic.Quotient nonzeroOne nonzeroOne → ℤ :=
  Quotient.lift puncturedWinding (fun _ _ h => (puncturedWinding_eq_iff_homotopic _ _).mpr h)

def puncturedFundamentalGroupEquiv :
    FundamentalGroup PuncturedComplex nonzeroOne ≃* Multiplicative ℤ where
  toFun q := Multiplicative.ofAdd (puncturedWindingClass q)
  invFun n := Path.Homotopic.Quotient.mk (includeLoop (turnLoop (Multiplicative.toAdd n)))
  left_inv q := by
    induction q using Path.Homotopic.Quotient.ind with
    | mk γ =>
      apply Quotient.sound
      apply (puncturedWinding_eq_iff_homotopic _ _).mp
      rw [puncturedWinding_include,winding_turnLoop]
      rfl
  right_inv n := by
    change Multiplicative.ofAdd (puncturedWinding (includeLoop (turnLoop n.toAdd))) = n
    rw [puncturedWinding_include,winding_turnLoop]
    rfl
  map_mul' p q := by
    induction p using Path.Homotopic.Quotient.ind with | mk γ =>
    induction q using Path.Homotopic.Quotient.ind with | mk δ =>
    change Multiplicative.ofAdd (puncturedWinding (δ.trans γ)) =
      Multiplicative.ofAdd (puncturedWinding γ + puncturedWinding δ)
    rw [puncturedWinding_trans,add_comm]

end WP.ComplexPhaseHomotopy
