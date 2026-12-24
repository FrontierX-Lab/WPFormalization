import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopPrincipal

/-! The fibre of the pinched point is exactly the ordered pair of branches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
variable (f l : B →ₐ[K] K)

local notation "D" => (f.equalizer l)
local notation "p" => Spec.algebraMap D B
local notation "z" => actualPinchOriginResidue f l

theorem point_ker : (point f o).asIdeal = RingHom.ker f.toRingHom := by
  change Ideal.comap f.toRingHom (IsLocalRing.maximalIdeal K) = _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

theorem point_max : (point f o).asIdeal.IsMaximal := by
  rw [point_ker]
  exact RingHom.ker_isMaximal_of_surjective f.toRingHom fun a =>
    ⟨algebraMap K B a,f.commutes a⟩

theorem point_closed : IsClosed ({point f o} : Set (pt B)) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (point_max f)

theorem separator {x : pt B} (hx : x ≠ point f o) :
    ∃ a : B, f a = 0 ∧ a ∉ x.asIdeal := by
  by_contra! ht
  apply hx
  symm
  apply PrimeSpectrum.ext
  apply (point_max f).eq_of_le x.isPrime.ne_top
  rw [point_ker]
  exact fun a ha => ht a ha

theorem fibre (x : pt B) :
    p x = point (z) o ↔ x = point f o ∨ x = point l o := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨a,ha,ha'⟩ := separator f hn.1
    obtain ⟨b,hb,hb'⟩ := separator l hn.2
    let t : D := ⟨a * b,by
      change f (a * b) = l (a * b)
      rw [map_mul,map_mul,ha,hb,zero_mul,mul_zero]⟩
    have ht : t ∈ (p x).asIdeal := by
      rw [h,point_ker,RingHom.mem_ker]
      change f (a * b) = 0
      rw [map_mul,ha,zero_mul]
    exact (x.isPrime.mem_or_mem (show a * b ∈ x.asIdeal from ht)).elim ha' hb'
  rintro (rfl|rfl)
  · rw [← Scheme.Hom.comp_apply,point_f]
  rw [← Scheme.Hom.comp_apply,point_l]

def away : (pt D).Opens := ⟨({point (z) o} : Set (pt D))ᶜ,(point_closed (z)).isOpen_compl⟩

theorem mem_away (x : pt B) :
    p x ∈ away f l ↔ x ≠ point f o ∧ x ≠ point l o := by
  change p x ≠ point (z) o ↔ _
  rw [Ne,fibre,not_or]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
