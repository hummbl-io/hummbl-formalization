// Which actions may run in each stop mode. An unknown mode is refused.
permit (principal, action, resource);
forbid (principal, action, resource) unless { ["normal", "haltNoncritical", "haltAll"].contains(context.mode) };
forbid (principal, action == Action::"mutating", resource) unless { context.mode == "normal" };
forbid (principal, action == Action::"readOnly", resource) when { context.mode == "haltAll" };
