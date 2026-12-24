import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSweepSplice

/-! Reversing the clock and the orientation of the mesh. -/

noncomputable section
set_option autoImplicit false
open Finset
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison.Sweep.Geometry

variable {A : Type*} (G : Geometry A)
variable {n i : ℕ} {a : ℝ} {x : ℕ → A} {s t : A}

def back (n : ℕ) (x : ℕ → A) (j : ℕ) : A := x (n + 1 - j)

theorem back_steps (h : G.Steps n a x) : G.Steps n a (back n x) := by
  intro j hj
  unfold back
  rw [G.symm, show n + 1 - (j + 1) = n - j by omega,
    show n + 1 - j = n - j + 1 by omega]
  exact h _ (by omega)

def Route (n : ℕ) (a : ℝ) (s t : A) :=
  {p : ℕ → A // p 0 = s ∧ p (n + 1) = t ∧ G.Steps n a p}

def broken (p : G.Route n a s t) : Finset ℕ :=
  (range (n + 1)).filter fun j => a < G.D (p.val j) (p.val (j + 1))

theorem broken_iff (p : G.Route n a s t) (e : ℕ) :
    e ∈ G.broken p ↔ e ≤ n ∧ a < G.D (p.val e) (p.val (e + 1)) := by
  simp [broken]

theorem reverse_iff (p : G.Route n a s t) (e : ℕ) :
    e ∈ reverse n G.broken p ↔ e ≤ n ∧ a < G.D (back n p.val e) (back n p.val (e + 1)) := by
  constructor
  · intro he
    obtain ⟨j, hj, rfl⟩ := mem_image.mp he
    obtain ⟨hj, ht⟩ := (G.broken_iff p j).mp hj
    refine ⟨by omega, ?_⟩
    unfold back
    rwa [G.flip, show n + 1 - (n - j + 1) = j by omega,
      show n + 1 - (n - j) = j + 1 by omega]
  · rintro ⟨he, ht⟩
    unfold back at ht
    rw [G.flip, show n + 1 - (e + 1) = n - e by omega,
      show n + 1 - e = n - e + 1 by omega] at ht
    exact mem_image.mpr ⟨n - e, (G.broken_iff p _).mpr ⟨by omega, ht⟩, by omega⟩

def toRight (p : G.Route n a s t) (j : ℕ) : Prop :=
  G.z (p.val (j + 1)) < G.z (p.val j)

def toLeft (p : G.Route n a s t) (j : ℕ) : Prop :=
  G.z (back n p.val (j + 1)) < G.z (back n p.val j)

theorem forward {p : G.Route n a s t} (ha : 0 < a) (hc : G.Contact n a p.val i) :
    Advance n G.broken G.toRight p i := by
  refine G.contact_advance (fun q : G.Route n a s t => q.val) G.broken_iff ha
    p.property.2.2 ?_ hc
  intro v hv h₀ h₁
  exact ⟨⟨v, h₀.trans p.property.1, h₁.trans p.property.2.1, hv⟩, fun _ _ => rfl⟩

theorem backward {p : G.Route n a s t} (ha : 0 < a)
    (hc : G.Contact n a (back n p.val) i) : Advance n (reverse n G.broken) G.toLeft p i := by
  refine G.contact_advance (fun q : G.Route n a s t => back n q.val) G.reverse_iff ha
    (G.back_steps p.property.2.2) ?_ hc
  intro v hv h₀ h₁
  have hvs : back n v 0 = s := by simpa [back, p.property.1] using h₁
  have hvt : back n v (n + 1) = t := by simpa [back, p.property.2.1] using h₀
  refine ⟨⟨back n v, hvs, hvt, G.back_steps hv⟩, fun j hj => ?_⟩
  change v (n + 1 - (n + 1 - j)) = v j
  rw [show n + 1 - (n + 1 - j) = j by omega]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison.Sweep.Geometry
