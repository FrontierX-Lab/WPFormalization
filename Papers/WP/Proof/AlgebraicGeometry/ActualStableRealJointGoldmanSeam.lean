import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFourWaist

/-! An amalgam of the two trinion bases along their common oriented generator. -/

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

open FreeGroup (of)
variable {H : Subgroup (Deck G.val)}

theorem signed_generator (B : FreeGroup Bool ≃* H) (z : H)
    (hz : B (of false) = z ∨ B (of false) = z⁻¹)
    {K : Type} [Group K] (a b : K) :
    ∃! f : H →* K, f z = a ∧ f (B (of true)) = b := by
  obtain ⟨c, hc⟩ : ∃ c : K, ∀ f : H →* K, f (B (of false)) = c ↔ f z = a := by
    rcases hz with h | h
    · exact ⟨a, fun f => by rw [h]⟩
    exact ⟨a⁻¹, fun f => by rw [h, map_inv, inv_inj]⟩
  let r : FreeGroup Bool →* K := FreeGroup.lift fun i => if i then b else c
  let f := r.comp B.symm.toMonoidHom
  have hf (i : Bool) : f (B (of i)) = if i then b else c := by
    simp [f, r]
  refine ⟨f, ⟨(hc f).mp (hf false), hf true⟩, ?_⟩
  intro g h
  have he : g.comp B.toMonoidHom = f.comp B.toMonoidHom := by
    apply FreeGroup.ext_hom
    rintro (_ | _)
    · exact ((hc g).mpr h.1).trans (hf false).symm
    exact h.2.trans (hf true).symm
  exact MonoidHom.ext fun x => by
    obtain ⟨v, rfl⟩ := B.surjective x
    exact DFunLike.congr_fun he v

variable {a : PSLAxis G.val} (S : CutSides a)

def seamWord (S : CutSides a) : wallStabilizer a :=
  ⟨a.deck, by rw [S.edgeCyclic]; exact Subgroup.mem_zpowers _⟩

theorem edge_ext {K : Type} [Group K] (f g : wallStabilizer a →* K)
    (h : f (seamWord S) = g (seamWord S)) (z : wallStabilizer a) : f z = g z := by
  have hz : z.val ∈ Subgroup.zpowers a.deck := S.edgeCyclic.le z.property
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hz
  have he : z = seamWord S ^ n := Subtype.ext (by rw [Subgroup.coe_zpow]; exact hn.symm)
  rw [he, map_zpow, map_zpow, h]

theorem split_generators (h : SeparatingPresentation.{0} S)
    (B : FreeGroup Bool ≃* componentStabilizer a S.left)
    (T : FreeGroup Bool ≃* componentStabilizer a S.right)
    (hb : (B (of false)).val = a.deck ∨ (B (of false)).val = a.deck⁻¹)
    (ht : (T (of false)).val = a.deck ∨ (T (of false)).val = a.deck⁻¹)
    {K : Type} [Group K] (s b t : K) :
    ∃! f : Word →* K, f a.deck = s ∧ f (B (of true)).val = b ∧ f (T (of true)).val = t := by
  let c := seamWord S
  let L₁ := componentStabilizer a S.left
  let L₂ := componentStabilizer a S.right
  obtain ⟨f, ⟨hs, hf⟩, uf⟩ := signed_generator B (edgeToLeft S c)
    (hb.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)) s b
  obtain ⟨g, ⟨hs', hg⟩, ug⟩ := signed_generator T (edgeToRight S c)
    (ht.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)) s t
  obtain ⟨k, ⟨hk, hk'⟩, uk⟩ := h.2 K f g
    (edge_ext S (f.comp (edgeToLeft S)) (g.comp (edgeToRight S)) (hs.trans hs'.symm))
  refine ⟨k, ⟨(hk (edgeToLeft S c)).trans hs, (hk _).trans hf, (hk' _).trans hg⟩, ?_⟩
  rintro q ⟨h₁, h₂, h₃⟩
  exact uk q ⟨DFunLike.congr_fun (uf (q.comp L₁.subtype) ⟨h₁, h₂⟩),
    DFunLike.congr_fun (ug (q.comp L₂.subtype) ⟨h₁, h₃⟩)⟩

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
