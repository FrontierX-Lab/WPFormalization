import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedCountableCutoffs

/-! The cotangent line at every original marked section has a smooth
positive Hermitian metric and a Chern connection on the analytic diagram.
The real psi classes are independent of both the connections and the
choice of algebraic frames. No partition or connection is an input. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology
open scoped ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}

variable {Y : ι → Family g n} [Countable ι] [∀ i, IsAffine (Y i).base]
    [∀ i, SmoothOfRelativeDimension (dimension g n) (Y i).ground]
    (hY : StableMarkedFamilyOver.chartAtlas Y) (hr : 2 < 2 * g + n)

theorem presentation_connections : Nonempty (presentation hY hr).Connections := by
  let P := pieces Y (dimension g n)
  let R := P.pairs hY hr
  let _ (i : ι) : LocallyOfFiniteType (Y i).ground := by
    have : Smooth (Y i).ground := SmoothOfRelativeDimension.smooth (dimension g n) _
    infer_instance
  obtain ⟨_, ⟨U⟩⟩ := P.exists_cutoffs R
  exact ⟨fun k => U.connection R k⟩

def markedPsi : Fin n → (presentation hY hr).C.evenClass 1 :=
  (presentation hY hr).psi (presentation_connections hY hr).some

theorem markedPsi_eq
    (T : ∀ k, (presentation hY hr).X.Frames k)
    (D : ∀ k, OpenComplexLineConnection (presentation hY hr).C
      ((presentation hY hr).X.line k (T k))) :
    markedPsi hY hr = (presentation hY hr).X.realPsi T D :=
  (presentation hY hr).psi_independent (presentation_connections hY hr).some T D

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
