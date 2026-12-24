import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointPairing

/-! At the original distinguished point, distances and the actual
four-face permutation intrinsically recover the outgoing visits and
the exact reversal of the original tree edges. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)

local notation "G" => c.contour.successorGraph

private theorem dist_to_original_point (x : Option V) :
    ((G).dist x none : ℤ) = c.contour.pointedLabel x - c.contour.pointedLabel none := by
  cases x with
  | none => simp
  | some v =>
    rw [c.contour.successorGraph_dist_point]
    change c.contour.label v - c.contour.minimum + 1 =
      c.contour.label v - (c.contour.minimum - 1)
    omega

/-- At the original distinguished point the downward darts are precisely
the original directed successor visits, with their original indices. -/
theorem repointedDescends_original_iff (d : Dart n) :
    c.repointedDescends none d ↔ d.2 = false := by
  rcases d with ⟨i,b⟩
  have hOriginal := c.contour.down_pointedLabel (c.down_edgeTarget i)
  have hLabel : c.contour.pointedLabel (c.dartVertex (i,true)) + 1 =
      c.contour.pointedLabel (c.dartVertex (i,false)) := hOriginal
  have hOut :=
    (dist_to_original_point c (c.dartVertex (i,false)))
  have hIn :=
    (dist_to_original_point c (c.dartVertex (i,true)))
  have hDown : (G).dist (c.dartVertex (i,true)) none + 1 =
      (G).dist (c.dartVertex (i,false)) none := by omega
  cases b
  · exact iff_of_true hDown rfl
  · have hNot : ¬ (G).dist (c.dartVertex (i,false)) none + 1 =
        (G).dist (c.dartVertex (i,true)) none := by omega
    exact iff_of_false hNot Bool.noConfusion

/-- The genuine numbered visit equipped with its distance orientation. -/
def originalDescendingDart (i : Fin n) : RepointedDescendingDart c none :=
  ⟨(i,false),(repointedDescends_original_iff c (i,false)).mpr rfl⟩

/-- The original vertices' labels, normalized at the original root
vertex, are read from distance to the distinguished point. -/
theorem label_sub_eq_dist_sub_original_point (v o : V) :
    c.label v - c.label o =
      ((G).dist (some v) none : ℤ) - (G).dist (some o) none := by
  rw [c.contour.successorGraph_dist_point,c.contour.successorGraph_dist_point]
  change c.label v - c.label o =
    c.label v - c.contour.minimum + 1 - (c.label o - c.contour.minimum + 1)
  omega

variable (p : c.OppositeCornerPairing)

/-- Pairing descending darts across the original quadrangular face
recovers exactly the original opposite visit of the same old edge. -/
theorem repointedDiagonalFlip_original (i : Fin n) :
    c.repointedDiagonalFlip p none (originalDescendingDart c i) =
      originalDescendingDart c (p.flip i) := by
  let d := originalDescendingDart c i
  let e := originalDescendingDart c (p.flip i)
  have hNe : e ≠ d := fun h => p.flip_ne_self i (congrArg (fun a => a.val.1) h)
  obtain ⟨k,_,hk⟩ := (c.faceOutgoing_iff_paired p i (p.flip i)).mpr (Or.inr rfl)
  have hFace : (⟦e.val⟧ : RepointedFace c p) = ⟦d.val⟧ := by
    apply (Quotient.sound ?_).symm
    exact ⟨(k : ℤ),by
      simpa only [d,e,originalDescendingDart,zpow_natCast,Equiv.Perm.coe_pow] using hk⟩
  have hSpec := c.repointedDiagonalFlip_spec p none d
  obtain ⟨x,_,hUnique⟩ := c.repointed_face_partner_unique p none d
  exact (hUnique _ hSpec).trans (hUnique _ ⟨hNe,hFace⟩).symm

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
