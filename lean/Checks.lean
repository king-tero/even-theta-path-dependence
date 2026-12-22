import Theta

set_option autoImplicit false
set_option warningAsError true

/-- info: 'Theta.to_vertex' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Theta.to_vertex

/-- info: 'Theta.no_return' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Theta.no_return

/-- info: 'Theta.reduce_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Theta.reduce_spec

/-- info: 'Theta.path_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Theta.path_ne

/-- info: 'Theta.common_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Theta.common_unique

/-- info: 'Theta.project_walk' does not depend on any axioms -/
#guard_msgs in
#print axioms Theta.project_walk

/-- info: 'Theta.project_labels' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Theta.project_labels

/-- info: 'Theta.core_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Theta.core_spec

/-- info: 'Theta.split_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Theta.split_count

/-- info: 'Theta.head_internal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Theta.head_internal

/-- info: 'Theta.separated_subfamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Theta.separated_subfamily

/-- info: 'Theta.copy_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Theta.copy_X

/-- info: 'Theta.copy_Y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Theta.copy_Y

/-- info: 'Theta.copy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Theta.copy_bound
