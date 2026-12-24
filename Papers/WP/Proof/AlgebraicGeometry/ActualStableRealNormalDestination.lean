import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalReach

/-! The destination is an invariant label even if several boundary lengths coincide. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.CoreSL WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped ENNReal

variable (l : SL2Lift (Deck (markedImage ρ)))
local notation "hG" => core_invariant (Deck (Γ)) l
open WP.Geometry.HyperbolicCollar
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l
open WP.V5.Local.Statements
variable (hL : ∀ i, 0 < L i) (i : Fin n)
open WP.V5.GenuineChildCut


open WP.V5.Local.FullWordCut

namespace OrderTrace

variable {g : ℕ} {D : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates D L)

variable (o : ℍ) (ho : o ∈ interior (coreDomain (Deck (BorderedWP.markedImage ρ))))

variable {a b c : Deck R.val}

variable {A B : BoundaryWall (coreDomain (Deck (BorderedWP.markedImage ρ)))}

open WP.V5.Local.WPSource
variable (M : GeometricMarkingGroup P) (φ : M.geometricAut)

theorem returns_iff (a b : Deck R.val) : returns a b ↔
    ∃ d, d * a * d⁻¹ = b ∨ d * a * d⁻¹ = b⁻¹ := by
  unfold returns
  apply exists_congr
  intro d
  unfold apart
  tauto

theorem returns_conj {a b : Deck R.val} (h : returns a b) (u : Deck R.val) :
    returns a (u * b * u⁻¹) := by
  obtain ⟨d,hd⟩ := (returns_iff a b).mp h
  rw [returns_iff]
  refine ⟨u*d,?_⟩
  rw [show u * d * a * (u * d)⁻¹ = u * (d * a * d⁻¹) * u⁻¹ by group]
  rcases hd with h|h
  · exact Or.inl (by rw [h])
  exact Or.inr (by rw [h]; group)

theorem returns_symm (h : returns a b) : returns b a := by
  obtain ⟨d,hd⟩ := (returns_iff a b).mp h
  rw [returns_iff]
  refine ⟨d⁻¹,?_⟩
  rcases hd with h|h
  · left
    rw [← h]
    group
  right
  rw [show b = (d * a * d⁻¹)⁻¹ from (inv_eq_iff_eq_inv.mpr h).symm]
  group

theorem returns_unique {i j : Fin n} (h : returns (P.generator i) a)
    (k : returns (P.generator j) a) : i = j := by
  obtain ⟨d,hd⟩ := (returns_iff _ _).mp (returns_symm k)
  have he := returns_conj h d
  rw [returns_iff] at he
  obtain ⟨u,hu⟩ := he
  by_contra hn
  apply P.distinct i j hn
  refine ⟨u,?_⟩
  have hn' : u * (P.generator i)⁻¹ * u⁻¹ = (u * P.generator i * u⁻¹)⁻¹ := by group
  rw [hn']
  rcases hd with h|h <;> rw [h] at hu
  · exact hu.imp Eq.symm (fun hh => inv_eq_iff_eq_inv.mpr hh |>.symm)
  rw [inv_inv] at hu
  exact hu.symm.imp Eq.symm (fun hh => inv_eq_iff_eq_inv.mpr hh |>.symm)

theorem returns_mark {j : Fin n} (h : returns (P.generator j) a) :
    returns (P.generator j) (φ.val a) := by
  obtain ⟨d,hd⟩ := ((M.geometric_mem _).mp φ.property).1 j
  have hh := returns_symm ((returns_map M φ _ _).mpr h)
  rw [hd] at hh
  have he := returns_symm (returns_conj hh d⁻¹)
  rwa [show d⁻¹ * (d * P.generator j * d⁻¹) * (d⁻¹)⁻¹ = P.generator j by group] at he

include hL in
theorem cuff_unique {i j : Fin n} (hh : incoming hG
    (cuffWall ρ i (hL i)) (cuffWall ρ j (hL j))) : i = j := by
  obtain ⟨z,hz⟩ := ρ.property.core_interior_nonempty
  have hi := runs_root ρ l z hz i (hL i)
  have hj := runs_root ρ l z hz j (hL j)
  have he := (incoming_iff ρ l hL z hz (run_label ρ l z hz hi) hi hj).mp hh
  exact returns_unique he ((returns_iff _ _).mpr ⟨1,Or.inl (by simp)⟩)

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
