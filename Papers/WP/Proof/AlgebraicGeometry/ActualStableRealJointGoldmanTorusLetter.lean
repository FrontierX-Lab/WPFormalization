import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTorusSides

/-! Use the adjacent-side relation to build a stable letter with the correct return edge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open scoped Pointwise UpperHalfPlane
open Leading.Fixed Leading.Fixed.Full

variable {a : PSLAxis G.val} (S : CutSides a)
local notation "U" => componentRegion a S.left
local notation "W" => componentRegion a S.right
local notation "H" => componentStabilizer a S.left

def adaptedLoop (P : PeripheralSystem G.val n) (S : CutSides a) (N : NonseparatingSides S) :=
  freePair (edgeToLeft S (seamWord S)) (edgeConjugateLeft N (seamWord S)) ∧
  Peripheral P (a.deck⁻¹ * returnEdge a.deck N.stableLetter)

theorem make_letter {u v : H} (hb : freePair u v) (hp : Peripheral P (u.val⁻¹ * v.val))
    {p q : Word} (hu : p * a.deck * p⁻¹ = u.val) (hv : q * a.deck * q⁻¹ = v.val)
    (hl : p⁻¹ • U = U) (hr : q⁻¹ • U = W) :
    ∃ N : NonseparatingSides S, adaptedLoop P S N := by
  let d := q⁻¹ * p
  have he : p • U = U := (inv_smul_eq_iff.mp hl).symm
  have hd : d • U = W := by rw [show d = q⁻¹ * p from rfl, mul_smul, he, hr]
  let N : NonseparatingSides S :=
    { stableLetter := d
      sideImage := hd
      conjugateEdgeLeft := by
        intro e
        have hw : e.val • W = W := S.edgeRight e.property
        change (d⁻¹ * e.val * d) • U = U
        rw [mul_smul, hd, mul_smul, hw, ← hd, inv_smul_smul] }
  let c : H := ⟨p, he⟩
  have h₁ : c⁻¹ * u * c = edgeToLeft S (seamWord S) := by
    apply Subtype.ext
    change p⁻¹ * u.val * p = a.deck
    rw [← hu]
    group
  have h₂ : c⁻¹ * v * c = edgeConjugateLeft N (seamWord S) := by
    apply Subtype.ext
    change p⁻¹ * v.val * p = (q⁻¹ * p)⁻¹ * a.deck * (q⁻¹ * p)
    rw [← hv]
    group
  refine ⟨N, ?_, ?_⟩
  · rw [← h₁, ← h₂]
    exact pair_conjugate hb c
  have ht := peripheral_conj hp p⁻¹
  have hx : p⁻¹ * (u.val⁻¹ * v.val) * (p⁻¹)⁻¹ = a.deck⁻¹ * returnEdge a.deck d := by
    rw [← hu, ← hv]
    unfold returnEdge d
    group
  rwa [hx] at ht

theorem opposite_pair_sides {u v : H} (hb : freePair u v) {p q : Word}
    (hu : p * a.deck * p⁻¹ = u.val) (hv : q * a.deck * q⁻¹ = v.val) :
    p⁻¹ • U ≠ q⁻¹ • U := by
  intro he
  let c : H := ⟨q * p⁻¹, by
    change (q * p⁻¹) • U = U
    rw [mul_smul, he, smul_inv_smul]⟩
  have h : c * u * c⁻¹ = v := by
    apply Subtype.ext
    change q * p⁻¹ * u.val * (q * p⁻¹)⁻¹ = v.val
    rw [← hu, ← hv]
    group
  obtain ⟨f, hf, hf'⟩ := (hb (Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).exists
  rw [← h, map_mul, map_mul, map_inv, hf, mul_one, mul_inv_cancel] at hf'
  exact (by decide : (1 : Multiplicative ℤ) ≠ Multiplicative.ofAdd 1) hf'

theorem torus_letter (E : Full puncturedTorus) :
    let s := E.P.sides (0 : Fin 1)
    ∃ N : NonseparatingSides s, adaptedLoop puncturedTorus.P s N := by
  let s := E.P.sides (0 : Fin 1)
  let X := componentRegion (E.axis (0 : Fin 1)) s.left
  have hs (u : componentStabilizer (E.axis (0 : Fin 1)) s.left)
      (p : Deck puncturedTorus.Source.val)
      (hu : p * (E.axis (0 : Fin 1)).deck * p⁻¹ = u.val) :
      (E.axis (0 : Fin 1)).deck • (p⁻¹ • X) = p⁻¹ • X := by
    have h : u.val • X = X := u.property
    rw [← hu, mul_smul, mul_smul] at h
    exact eq_inv_smul_iff.mpr h
  obtain ⟨u, v, hb, hp, hu, hv⟩ := torus_free_pair E
  obtain ⟨p, h₁⟩ := isConj_iff.mp hu
  obtain ⟨q, h₂⟩ := isConj_iff.mp hv
  have hn := opposite_pair_sides s hb h₁ h₂
  rcases torus_sides E p⁻¹ (hs u p h₁) with hl | hr
  · exact make_letter s hb hp h₁ h₂ hl
      ((torus_sides E q⁻¹ (hs v q h₂)).resolve_left (fun h => hn (hl.trans h.symm)))
  have hp' : Peripheral puncturedTorus.P (v.val⁻¹ * u.val) := by
    simpa only [mul_inv_rev, inv_inv] using peripheral_inverse hp
  exact make_letter s (pair_swap hb) hp' h₂ h₁
    ((torus_sides E q⁻¹ (hs v q h₂)).resolve_right (fun h => hn (hr.trans h.symm))) hr

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
