import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameVanishing

/-! All six pairs of the four original power sections have disjoint
zero schemes over the centre. This holds on a common open neighbourhood
of the base point, before any restriction to a coordinate disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.Cohomology
open Filter
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing

open ArbitraryLogarithmic ComplexEtale
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {R : Type} [CommRing R] {g n d : ℕ}
    {G : StableMarkedCurveFamily (pt R) g n}
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase G
local notation "O" => charts G
variable {i j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase G).size}
    {t : Point G.prestable.curve}

open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

structure PowerPair (G : StableMarkedCurveFamily (pt R) g n) where
  cubic : actualStablePowerPiece G 3
  quad : actualStablePowerPiece G 2

variable {k l : ℕ}

def main (L : Terms G k l) : PowerPair G :=
  ⟨⟨L.c,L.hc⟩,⟨L.q,L.hq⟩⟩

def other (L : Terms G k l) : PowerPair G :=
  ⟨⟨L.h,L.hh⟩,⟨L.i,L.hi⟩⟩

def separatedOpen {d e : ℕ} (v : actualStablePowerPiece G d)
    (w : actualStablePowerPiece G e) : Set (pt R) :=
  Openness.separate G.prestable.projection (ideal G v) (ideal G w)

def apartLocus (L : Terms G k l) : Set (pt R) :=
  separatedOpen (main L).cubic (main L).quad ∩
  separatedOpen (other L).cubic (other L).quad ∩
  separatedOpen (main L).cubic (other L).cubic ∩
  separatedOpen (main L).cubic (other L).quad ∩
  separatedOpen (main L).quad (other L).cubic ∩
  separatedOpen (main L).quad (other L).quad

theorem isOpen_separated {d e : ℕ} (v : actualStablePowerPiece G d)
    (w : actualStablePowerPiece G e) : IsOpen (separatedOpen v w) := by
  let _ := G.prestable.proper
  exact Openness.isOpen_separate _ _ _

theorem isOpen_apartLocus (L : Terms G k l) : IsOpen (apartLocus L) := by
  unfold apartLocus
  repeat' first | apply IsOpen.inter | apply isOpen_separated

variable {K : Type} [Field K] [IsAlgClosed K] {S : Scheme.{0}}
    {U : StableMarkedCurveFamily S g n} {p : pt R ⟶ S} {z : pt K ⟶ pt R}

theorem pair_apart (B : TripleFrame U)
    (C : Divisor (cartesianStableFamily U (z ≫ p)) 3)
    (Q : Divisor (cartesianStableFamily U (z ≫ p)) 2)
    (H : Divisor (cartesianStableFamily U (z ≫ p)) 3)
    (I : Divisor (cartesianStableFamily U (z ≫ p)) 2)
    (a : Data (B.read (z ≫ p)) C.count Q.count)
    (L : Terms (cartesianStableFamily U p) C.count Q.count)
    (ec : a.cubic = C.toCut) (eq : a.quad = Q.toCut)
    (hm : Apart a.cubic a.quad) (ha : Apart H.toCut I.toCut) (h : a.Allowed H.toCut I.toCut)
    (reads : L.reads (specialize U p z) a H.toCut I.toCut) :
    z (IsLocalRing.closedPoint K) ∈ apartLocus L := by
  have hc := of_raw L.c L.hc C (reads.1.trans (congrArg Cut.eqn ec))
  have hq := of_raw L.q L.hq Q (reads.2.1.trans (congrArg Cut.eqn eq))
  have hh := of_raw L.h L.hh H reads.2.2.1
  have hi := of_raw L.i L.hi I reads.2.2.2
  rw [ec,eq] at hm
  have h₁ := h.cc
  have h₂ := h.cq
  have h₃ := h.qc
  have h₄ := h.qq
  rw [ec] at h₁ h₂
  rw [eq] at h₃ h₄
  exact ⟨⟨⟨⟨⟨(apart_iff U p z _ _ C Q hc hq).mpr (disjoint C Q hm),
    (apart_iff U p z _ _ H I hh hi).mpr (disjoint H I ha)⟩,
    (apart_iff U p z _ _ C H hc hh).mpr (disjoint C H h₁)⟩,
    (apart_iff U p z _ _ C I hc hi).mpr (disjoint C I h₂)⟩,
    (apart_iff U p z _ _ Q H hq hh).mpr (disjoint Q H h₃)⟩,
    (apart_iff U p z _ _ Q I hq hi).mpr (disjoint Q I h₄)⟩

theorem seed_apart {z : Point (pt R)} (B : TripleFrame U)
    (H : High (cartesianStableFamily U p)) (L : Seed p B H z) :
    z (IsLocalRing.closedPoint ℂ) ∈ apartLocus L.terms :=
  pair_apart B L.pair.C L.pair.Q L.pair.H L.pair.I L.pair.data L.terms
    L.pair.cubic L.pair.quad L.pair.main L.pair.aux L.pair.cross L.reads

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing
