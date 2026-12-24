import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRational

/-! Integration on compact orbits, without choosing a valuative criterion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

open MeasureTheory

def topPair (h : CompactSpace (domains hr).Orbits) : Top hr →ₗ[ℝ] ℝ := by
  let _ := h
  exact (Pieces.compactCover (comparisons hr)).pair (comparisons hr)

theorem topPair_eq (h : CompactSpace (domains hr).Orbits) {N : ℕ} (U : (domains hr).FiniteCover N) :
    topPair hr h = U.pair (comparisons hr) := by
  let _ := h
  exact U.pair_eq (comparisons hr) (Pieces.compactCover (comparisons hr))

theorem topPair_mk (h : CompactSpace (domains hr).Orbits) {N : ℕ} (U : (domains hr).FiniteCover N)
    (β : (charts hr).C.closedForms (2 * WP.dimension g n)) :
    topPair hr h (((charts hr).C.exactForms (2 * WP.dimension g n)).mkQ β) =
      ∑ k, ∫ z, (U.normalized (comparisons hr) k).realWeight z *
        β.val.val (U.piece k).target z (Pi.basisFun ℝ (Fin (2 * WP.dimension g n))) := by
  rw [topPair_eq hr h U]
  exact U.pair_mk (comparisons hr) β

def integrateOfCompact (h : CompactSpace (domains hr).Orbits) : Carrier hr →ₗ[ℝ] ℝ :=
  (charts hr).C.integrateEven (WP.dimension g n) (topPair hr h)

theorem integrateOfCompact_eq (h : CompactSpace (domains hr).Orbits) (v : Valuative g n) :
    integrateOfCompact hr h = integrate hr v := rfl

open scoped DirectSum
variable (h : CompactSpace (domains hr).Orbits)


private def jointProduct {A : Type} [CommRing A] (k : A) (p : Fin n → A)
    (m : ℕ) (d : Fin n → ℕ) : A := k ^ m * ∏ i, p i ^ d i

/-- Integration of the actual Chern classes requires no comparison with a WP form. -/
def compactMixed (h : CompactSpace (domains hr).Orbits) (m : ℕ) (d : Fin n → ℕ) : ℝ :=
  integrateOfCompact hr h (@jointProduct n (Carrier hr) (ring hr) (kappa₁ hr) (marked hr) m d)

variable (wpForm : DegreeTwo hr) (hw : wpForm = (2 * Real.pi ^ 2) • logarithmic hr)

def realizedOfCompact : WP.External.DMClasses.{0} g n :=
  (charts hr).C.actualDMClasses (topPair hr h) (logarithmic hr) wpForm (psi hr) hw

theorem realizedOfCompact_integral :
    (realizedOfCompact hr h wpForm hw).integral = integrateOfCompact hr h := rfl

theorem realizedOfCompact_psi (i : Fin n) :
    (realizedOfCompact hr h wpForm hw).psi i = marked hr i := rfl

theorem realizedOfCompact_kappa :
    (realizedOfCompact hr h wpForm hw).kappa₁ = kappa₁ hr := rfl

theorem realizedOfCompact_wp :
    (realizedOfCompact hr h wpForm hw).wpClass =
    DirectSum.of (charts hr).C.evenClass 1 wpForm := rfl

theorem realizedOfCompact_mixed (m : ℕ) (d : Fin n → ℕ) :
    WP.External.mixedIntegral (realizedOfCompact hr h wpForm hw) m d = compactMixed hr h m d := rfl

theorem realizedOfCompact_support (m : ℕ) (d : Fin n → ℕ) (hd : m + ∑ i, d i ≠ WP.dimension g n) :
    WP.External.mixedIntegral (realizedOfCompact hr h wpForm hw) m d = 0 :=
  (realizedOfCompact hr h wpForm hw).dimension_vanish m d hd

theorem compactMixed_eq (v : Valuative g n) (m : ℕ) (d : Fin n → ℕ) :
    compactMixed hr h m d = mixed hr v m d := rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
