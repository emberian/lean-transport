import Fixture.Rules

namespace Fixture.RuleChecks
open Fixture.Rules

theorem needsCert : Fixture.Rules.Contract := by exact certificate
theorem keepsType : Contract := by trivial

end Fixture.RuleChecks
