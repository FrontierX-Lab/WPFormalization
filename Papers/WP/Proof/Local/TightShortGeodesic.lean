import Papers.WP.Proof.Local.TightMinimalClass

/-! A short tight geodesic always gives a simple short tight geodesic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightMinimum
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift ConvexDomain
open WP.V5.Local.WordMinimum
open Protected WP.V5.Local.BorderedWP

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

open TightWords CuspShore PrunedWeights CuspAxisTest

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments TightGeometry
variable {g : ℕ} (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0))

local notation "Z₀" => geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X
local notation "L₀" => Fin.append (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin n => 0)
set_option quotPrecheck false
local notation "P₀" => actualWPPeripheral g (0 + n) (wpSlice_admissible X).1
local notation "q₀" => marking g (0 + n) (L₀) X

theorem proper_of_survives (a : Z₀) (ha : Survives (P₀) a.val) :
    geodesics.IsProper a :=
  ⟨fun he => ha ((TightDictionary.cap_iff (P₀) a.val (referenceUnorientedWord 1)).mp he),
    fun i => Fin.elim0 i⟩

-- The marked-surface section and the primitive length field use the same dependent index.
theorem minimal_tight (ht : geodesics.NoSimpleLengthTies (X := X))
    {w : ReferenceUnorientedWord (actualWPReference g (0 + n) (wpSlice_admissible X).1)}
    (h : Least (q₀) w) : TightPointLaw.Minimum (q₀) w := by
  refine minimum_of_least _ (append_zero_lengths 0 n) ?_ h
  intro u v hu hv hs hs' he
  let a : Z₀ := ⟨u, TightPointLaw.positive (q₀) (append_zero_lengths 0 n) u hs⟩
  let b : Z₀ := ⟨v, TightPointLaw.positive (q₀) (append_zero_lengths 0 n) v hs'⟩
  exact congrArg Subtype.val
    (ht a b hu hv (proper_of_survives X a hs) (proper_of_survives X b hs') he)

theorem short_tight_has_simple (b : ℝ) (ht : geodesics.NoSimpleLengthTies (X := X))
    (h : ∃ γ : Z₀, geodesics.primitive γ ∧ geodesics.IsTight γ ∧ geodesics.length γ ≤ b) :
    ∃ γ : Z₀, geodesics.primitive γ ∧ geodesics.IsTight γ ∧
      geodesics.simple γ ∧ geodesics.length γ ≤ b := by
  obtain ⟨γ,_,hγ,hb⟩ := h
  have hn := ((TightPointLaw.tight_iff X γ).mp hγ).1
  have hpos := TightPointLaw.positive (q₀) (append_zero_lengths 0 n)
  obtain ⟨w,hp,hw⟩ := exists_least (q₀) hpos (w := γ.val) hn
  let c : Z₀ := ⟨w, hpos w hw.1⟩
  exact ⟨c, hp, (TightPointLaw.tight_iff X c).mpr (minimal_tight X ht hw),
    marked_simple (q₀) (append_zero_lengths 0 n) hw, (hw.2 γ.val hn).trans hb⟩

end WP.V5.GenuineChildCut.TightMinimum
